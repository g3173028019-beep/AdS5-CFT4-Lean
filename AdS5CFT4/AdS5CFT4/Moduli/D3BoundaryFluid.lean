import AdS5CFT4.Moduli.D3BlackStress

/-! The energy and pressure are genuine limits of the renormalized cutoff
stress of the same black solution that fixes the temperature and entropy. -/
noncomputable section
namespace AdS5CFT4.Moduli.Black
open Filter Set
open scoped Topology

def energy (L H G : ℝ) := 3*H^4/(16*Real.pi*G*L^5)
def pressure (L H G : ℝ) := H^4/(16*Real.pi*G*L^5)

theorem stress_uv {L H G : ℝ} (hL : 0<L) (hH : 0<H) (hG : 0<G) :
    Tendsto (fun u ↦ stressB L H G u .t .t) atTop (𝓝 (energy L H G)) ∧
    ∀ i : Fin 3, Tendsto (fun u ↦ stressB L H G u (.y i) (.y i)) atTop (𝓝 (pressure L H G)) := by
  have hs : Tendsto (fun u : ℝ ↦ H/u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hw : Tendsto (wcut H) atTop (𝓝 1) := by
    change Tendsto (fun u : ℝ ↦ Real.sqrt (1-(H/u)^4)) _ _
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (hs.pow 4)).sqrt
  constructor
  · have hc : ContinuousAt (fun w : ℝ ↦ (3*H^4/(8*Real.pi*G*L^5))*(w^2/(1+w))) 1 := by
      fun_prop (disch := norm_num)
    have he := hc.tendsto.comp hw
    convert he.congr' (show (fun u ↦ (3*H^4/(8*Real.pi*G*L^5))*
        ((wcut H u)^2/(1+wcut H u))) =ᶠ[atTop] _ from by
      filter_upwards [eventually_gt_atTop H] with u hu
      exact (actual_cutoff_stress hL hH hG hu).1.symm) using 2
    unfold energy; ring
  · intro i
    have hc : ContinuousAt (fun w : ℝ ↦ (H^4/(8*Real.pi*G*L^5))*((2-w)/(w*(1+w)))) 1 := by
      fun_prop (disch := norm_num)
    have he := hc.tendsto.comp hw
    convert he.congr' (show (fun u ↦ (H^4/(8*Real.pi*G*L^5))*
        ((2-wcut H u)/(wcut H u*(1+wcut H u)))) =ᶠ[atTop] _ from by
      filter_upwards [eventually_gt_atTop H] with u hu
      exact ((actual_cutoff_stress hL hH hG hu).2 i).symm) using 2
    unfold pressure; ring

theorem equilibrium_identities {L H G : ℝ} (hL : 0<L) (hH : 0<H) :
    energy L H G = 3*pressure L H G ∧ energy L H G+pressure L H G =
      hawkingT L H * horizonEntropy L H G := by
  rw [horizon_entropy_exact hL hH]
  unfold energy pressure hawkingT
  constructor <;> field_simp <;> ring

theorem membrane_first_law {L H G : ℝ} (hL : 0<L) (hH : 0<H) :
    deriv (fun h ↦ energy L h G) H = hawkingT L H * deriv (fun h ↦ horizonEntropy L h G) H := by
  have e : (fun h ↦ horizonEntropy L h G) =ᶠ[𝓝 H] (fun h ↦ (h/L)^3/(4*G)) := by
    filter_upwards [eventually_gt_nhds hH] with h hh
    exact horizon_entropy_exact hL hh G
  rw [e.deriv_eq]
  unfold energy hawkingT
  simp
  field_simp
  <;> ring

#print axioms stress_uv
#print axioms membrane_first_law
end AdS5CFT4.Moduli.Black
