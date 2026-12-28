import AdS5CFT4.Moduli.D3RoundAction
import AdS5CFT4.Moduli.D3EuclideanRicci

/-! Hawking–Page is a comparison between two different smooth bulk
fillings of the *same* boundary. Before subtracting, match the physical
circumference of their cutoff time circles. There is no arbitrary
finite counterterm difference for identical induced geometries. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global
open Filter Set
open scoped Topology BigOperators

def redshift (L H c : ℝ) := Real.sqrt (F L (mass L H) c/F L 0 c)
def actionDifference (L G H β c : ℝ) :=
  EUaction L G β (mass L H) H c (euclideanScalar L (mass L H))-
  EUaction L G (β*redshift L H c) 0 0 c (euclideanScalar L 0)

theorem matched_circle {L H c : ℝ} (hL : 0<L) (hH : 0<H) (hc : H<c) (β : ℝ) :
    (β*redshift L H c)*Real.sqrt (F L 0 c)=β*Real.sqrt (F L (mass L H) c) := by
  have h := thermal_pos L (hH.trans hc)
  unfold redshift
  rw [Real.sqrt_div (outside_pos hL hH hc).le]
  field_simp [(Real.sqrt_pos.mpr h).ne']

theorem cutoff_shift {L H c : ℝ} (hL : 0<L) (hH : 0<H) (hc : H<c) :
    c^2*F L 0 c*(1-redshift L H c)=mass L H/(1+redshift L H c) := by
  have hr := hH.trans hc
  have h0 := thermal_pos L hr
  have hb := outside_pos hL hH hc
  have hw : 0≤redshift L H c := Real.sqrt_nonneg _
  have hq : (redshift L H c)^2=F L (mass L H) c/F L 0 c := Real.sq_sqrt (div_pos hb h0).le
  have em : F L (mass L H) c=F L 0 c-mass L H/c^2 := by simp [F]
  have hs : c^2*F L 0 c*(1-(redshift L H c)^2)=mass L H := by
    rw [hq,em]
    field_simp [h0.ne',hr.ne']
    ring
  apply (eq_div_iff (by positivity : 1+redshift L H c≠0)).2
  linear_combination hs

theorem exact_action_difference {L G H c : ℝ} (hL : 0<L) (hG : 0<G) (hH : 0<H)
    (hc : H<c) (β : ℝ) :
    actionDifference L G H β c =
      β*(2*Real.pi^2)/(8*Real.pi*G)*
       (2*mass L H-H^4/L^2-3*(mass L H/(1+redshift L H c))) := by
  have hp := hH.trans hc
  have bh := fun (t : ℝ) (ht : H<t) ↦ outside_pos hL hH ht
  have th := fun (t : ℝ) (ht : 0<t) ↦ thermal_pos L ht
  unfold actionDifference
  rw [finite_EU_action hL hG hH.le hc bh _ (fun _ ht ↦ Euclidean_scalar_on_shell hL
    (hH.trans ht) (bh _ ht)),finite_EU_action hL hG le_rfl hp th _
    (fun _ ht ↦ Euclidean_scalar_on_shell hL ht (th _ ht)),←cutoff_shift hL hH hc]
  unfold F FD
  field_simp [hp.ne',hL.ne',hG.ne',Real.pi_ne_zero]
  ring

private def reversedShift (L H t : ℝ) := Real.sqrt (1-mass L H*t^4/(t^2+1/L^2))

theorem redshift_limit {L H : ℝ} (hL : 0<L) (hH : 0<H) :
    Tendsto (redshift L H) atTop (𝓝 1) := by
  have eq : ∀c>H, redshift L H c=reversedShift L H (c⁻¹) := by
    intro c hc
    have h := hH.trans hc
    have h0 : 0<1+c^2/L^2 := by positivity
    have hi : 0<c⁻¹^2+1/L^2 := by positivity
    unfold redshift reversedShift F
    congr 1
    simp only [zero_div,sub_zero]
    field_simp [h0.ne',hi.ne',h.ne',hL.ne'] <;> ring
  have hden : (0:ℝ)^2+1/L^2≠0 := by positivity
  have hcont : ContinuousAt (reversedShift L H) 0 := by
    unfold reversedShift
    fun_prop (disch := positivity)
  have hlim := hcont.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun c : ℝ ↦ c⁻¹) atTop (𝓝 0))
  have hzero : reversedShift L H 0=1 := by simp [reversedShift]
  rw [hzero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop H] with c hc
  exact (eq c hc).symm

def relativeFree (L G H : ℝ) := Real.pi*H^2/(8*G)*(1-H^2/L^2)

/-- Actual finite-cutoff Euclidean action difference has the stated
renormalized limit (thermal AdS sets the common free-energy origin). -/
theorem matched_Euclidean_limit {L G H : ℝ} (hL : 0<L) (hG : 0<G) (hH : 0<H) (β : ℝ) :
    Tendsto (actionDifference L G H β) atTop (𝓝 (β*relativeFree L G H)) := by
  have hw := redshift_limit hL hH
  let g := fun w : ℝ ↦ β*(2*Real.pi^2)/(8*Real.pi*G)*(2*mass L H-H^4/L^2-3*(mass L H/(1+w)))
  have e : ContinuousAt g 1 := by unfold g; fun_prop (disch := norm_num)
  have h := e.tendsto.comp hw
  have eg : g 1=β*relativeFree L G H := by
    unfold g relativeFree mass
    field_simp; ring
  rw [eg] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop H] with c hc
  exact (exact_action_difference hL hG hH hc β).symm

#print axioms exact_action_difference
#print axioms matched_Euclidean_limit
end AdS5CFT4.Moduli.Global
