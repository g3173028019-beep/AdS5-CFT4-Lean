import AdS5CFT4.Localization.D5Wrapped
import AdS5CFT4.Localization.D5Occupation

/-! # Canonical Fermi threshold versus the renormalized D5 disk
Control the soft grand potential uniformly over **all** real chemical
potentials; the canonical infimum has the same strong-source limit as
the induced D5 area. The additional extensive-rank asymptotics needed
to replace the continuum functional by the exact finite determinant
are deliberately not postulated. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.D5Dictionary
open D5Flux D5Occupation

def soft (b x : ℝ) := log (1+exp (b*x))/b
def grand (b ν μ : ℝ) := ν*μ+angular 0 π (fun x ↦ soft b (x-μ))
def free (b ν : ℝ) := sInf (range (grand b ν))

theorem soft_bounds {b : ℝ} (hb : 0<b) (x : ℝ) :
    max x 0≤soft b x ∧ soft b x≤max x 0+log 2/b := by
  have hlo : exp (b*max x 0)≤1+exp (b*x) := by
    by_cases hx : 0≤x
    · rw [max_eq_left hx];linarith
    · rw [max_eq_right (le_of_not_ge hx),mul_zero,exp_zero];linarith [exp_pos (b*x)]
  have hhi : 1+exp (b*x)≤2*exp (b*max x 0) := by
    have h1 : 1≤exp (b*max x 0) := one_le_exp (mul_nonneg hb.le (le_max_right ..))
    have h2 := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left x 0) hb.le)
    linarith
  have lo := log_le_log (exp_pos _) hlo
  have hi := log_le_log (by positivity) hhi
  rw [log_exp] at lo
  rw [log_mul (by norm_num : (2:ℝ)≠0) (exp_pos _).ne',log_exp] at hi
  exact ⟨(le_div_iff₀ hb).mpr (by linarith), (div_le_iff₀ hb).mpr (by
    field_simp [hb.ne'] at hi ⊢
    nlinarith [mul_le_mul_of_nonneg_left hi hb.le])⟩

theorem grand_bounds {b : ℝ} (hb : 0<b) (ν μ : ℝ) :
    canonical ν μ≤grand b ν μ ∧ grand b ν μ≤canonical ν μ+log 2/b := by
  let w := fun t : ℝ ↦ (sin t)^2
  let l := fun t : ℝ ↦ w t*hinge μ (cos t)
  let m := fun t : ℝ ↦ w t*soft b (cos t-μ)
  let h := fun t : ℝ ↦ l t+w t*(log 2/b)
  have cl : Continuous l := by unfold l w hinge;fun_prop
  have cm : Continuous m := by unfold m w soft;fun_prop (disch := intro x;positivity)
  have ch : Continuous h := by unfold h l w hinge;fun_prop
  have lo : ∀ t,l t≤m t := fun t ↦ mul_le_mul_of_nonneg_left (soft_bounds hb _).1 (sq_nonneg _)
  have hi (t : ℝ) : m t≤h t := by
    simpa [m,h,l,hinge,w,mul_add] using
      mul_le_mul_of_nonneg_left (soft_bounds hb (cos t-μ)).2 (sq_nonneg (sin t))
  have p : (∫ t in (0:ℝ)..π,l t)≤(∫ t in (0:ℝ)..π,m t) := (intervalIntegral.integral_mono_on pi_pos.le (cl.intervalIntegrable ..) (cm.intervalIntegrable ..)
    (fun x _ ↦ lo x))
  have q : (∫ t in (0:ℝ)..π,m t)≤(∫ t in (0:ℝ)..π,h t) := (intervalIntegral.integral_mono_on pi_pos.le (cm.intervalIntegrable ..) (ch.intervalIntegrable ..)
    (fun x _ ↦ hi x))
  have U : (2/π)*(∫ t in (0:ℝ)..π,h t)=(2/π)*(∫ t in (0:ℝ)..π,l t)+log 2/b := by
    unfold h w
    rw [intervalIntegral.integral_add (cl.intervalIntegrable ..) (by apply Continuous.intervalIntegrable;fun_prop),
      intervalIntegral.integral_mul_const,integral_sin_sq]
    simp;field_simp
  have hpos : (0:ℝ)≤2/π := by positivity
  change ν*μ+(2/π)*(∫ t in (0:ℝ)..π,l t)≤ν*μ+(2/π)*(∫ t in (0:ℝ)..π,m t) ∧
    ν*μ+(2/π)*(∫ t in (0:ℝ)..π,m t)≤ν*μ+(2/π)*(∫ t in (0:ℝ)..π,l t)+log 2/b
  constructor
  · linarith [mul_le_mul_of_nonneg_left p hpos]
  · linarith [mul_le_mul_of_nonneg_left q hpos]

theorem canonical_strong {θ : ℝ} (hθ : θ∈Icc (0:ℝ) π) :
    Tendsto (fun b : ℝ ↦ free b (fraction θ)) atTop (𝓝 (2/(3*π)*sin θ^3)) := by
  have bound (b : ℝ) (hb : 0<b) :
      moment θ≤free b (fraction θ) ∧ free b (fraction θ)≤moment θ+log 2/b := by
    have cl (x : ℝ) := (canonical_lower hθ x).trans (grand_bounds hb (fraction θ) x).1
    have lower : moment θ∈lowerBounds (range (grand b (fraction θ))) := by rintro _ ⟨x,rfl⟩;exact cl x
    exact ⟨le_csInf (Set.range_nonempty _) lower,(csInf_le ⟨_,lower⟩ (mem_range_self (cos θ))).trans
      ((grand_bounds hb (fraction θ) (cos θ)).2.trans_eq (by rw [canonical_exact hθ]))⟩
  rw [←moment_value]
  have H := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (log 2)).const_add (moment θ)
  simp only [mul_zero,add_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb using (bound b hb).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    exact (bound b hb).2.trans_eq (by ring)

/-- Include the *same-cutoff* induced physical perimeter subtraction of
the underlying circular disk. The F1 displacement is k in our convention. -/
theorem matching_actions {L gs α r R θ : ℝ} (hL : 0<L) (hg : 0<gs) (hα : 0<α)
    (hr : 0<r) (hR : 0<R) {N k : ℕ} (hN : 0<N) (hθ : θ∈Icc 0 π)
    (flux : AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (fill : fraction θ=(k:ℝ)/N) :
    scale L gs α*(2*π*α/L^2)*(balance θ)=k ∧
    Tendsto (fun ε ↦ -scale L gs α*tension θ (balance θ)*WilsonDisk.renArea R ε)
      (𝓝[>] (0:ℝ)) (𝓝 ((N:ℝ)*(L^2/α)*moment θ)) ∧
    Tendsto (fun b : ℝ ↦ free b ((k:ℝ)/N)) atTop (𝓝 (moment θ)) := by
  have S := quantized_scale hL hg hα hr N flux
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  refine ⟨?_,?_,?_⟩
  · rw [S.2,balance_fraction,fill,charge];field_simp
  · have H := (WilsonDisk.renArea_limit hR).const_mul (-scale L gs α*tension θ (balance θ))
    convert H using 2
    rw [S.1,saddle_tension hθ,moment_value];field_simp
  · rw [←fill,moment_value];exact canonical_strong hθ

#print axioms canonical_strong
#print axioms matching_actions
end AdS5CFT4.Localization.D5Dictionary
