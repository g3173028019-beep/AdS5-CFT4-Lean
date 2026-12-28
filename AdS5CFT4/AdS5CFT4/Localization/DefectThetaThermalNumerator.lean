import AdS5CFT4.Localization.DefectThetaThermalBoundary

/-! Along the physical strip toward τ=σ/2, rank divisible by three:
the prescribed uniform-holonomy decorated index has a genuine simple pole,
whose residue is a nonzero finite theta product. This is not an assertion
about the full contour-integrated 4d index. -/
namespace AdS5CFT4.Localization.DefectIndexTheta
open Complex Filter
open scoped Topology

theorem theta_continuousAt {q z:ℂ} (Q:‖q‖<1) (hz:z≠0) :
    ContinuousAt (theta q) z := by
  unfold theta
  exact (poch_continuous Q).continuousAt.mul ((poch_continuous Q).continuousAt.comp
    (continuousAt_const.div continuous_id.continuousAt hz))

theorem theta_pow_nonzero {q z:ℂ} (Q:‖q‖<1) (h1:‖q‖<‖z‖) (h2:‖z‖<1)
    {N:ℕ} (hN:N≠0) : theta (q^N) (z^N)≠0 := by
  apply theta_open_strip_nonzero
  · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) Q hN
  · rw [norm_pow,norm_pow]; exact pow_lt_pow_left₀ h1 (norm_nonneg q) hN
  · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) h2 hN

noncomputable def thermalNumerator (σ τ : ℂ) (n:ℕ) : ℂ :=
  (theta ((thermalQ σ)^(n+1)) ((genericB σ τ)^(n+1))/theta (thermalQ σ) (genericB σ τ)) *
  (theta ((thermalQ σ)^(n+1)) ((genericC σ τ)^(n+1))/theta (thermalQ σ) (genericC σ τ)) *
  theta (thermalQ σ) (genericD σ τ) *
  (poch (thermalQ σ) (thermalQ σ)/poch ((thermalQ σ)^(n+1)) ((thermalQ σ)^(n+1)))^2

theorem thermal_divide {σ τ : ℂ} (hσ:0<σ.im) (n:ℕ)
    (hb : theta (thermalQ σ) (genericB σ τ)≠0)
    (hc : theta (thermalQ σ) (genericC σ τ)≠0)
    (hd : theta (thermalQ σ) (genericD σ τ)≠0) :
    genericPhysicalIndex σ τ n =
      thermalNumerator σ τ n/theta ((thermalQ σ)^(n+1)) ((genericD σ τ)^(n+1)) := by
  rw [genericPhysical_exact hσ n hb hc hd]
  unfold thermalNumerator
  rw [div_div_eq_mul_div]
  ring

theorem boundaryNumerator_nonzero {σ : ℂ} (hσ:0<σ.im) (n:ℕ) :
    thermalNumerator σ (boundaryTau σ 0) n≠0 := by
  let q := thermalQ σ
  let b := genericB σ (boundaryTau σ 0)
  let c := genericC σ (boundaryTau σ 0)
  let d := genericD σ (boundaryTau σ 0)
  have Q : ‖q‖<1 := qmag hσ
  have QN : ‖q^(n+1)‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) Q (by omega)
  have hT : (boundaryTau σ 0).im = σ.im/2 := by rw [boundaryTau_im]; ring
  have hb := B_in_strip (by rw [hT]; linarith) (by rw [hT]; linarith)
  have hc := C_in_strip (by rw [hT]; linarith) (by rw [hT]; linarith)
  have hb0 : theta q b≠0 := theta_open_strip_nonzero Q hb.1 hb.2
  have hc0 : theta q c≠0 := theta_open_strip_nonzero Q hc.1 hc.2
  have hd0 : theta q d≠0 := boundaryD_nonzero_theta hσ
  unfold thermalNumerator
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (div_ne_zero (theta_pow_nonzero Q hb.1 hb.2 (by omega)) hb0)
      (div_ne_zero (theta_pow_nonzero Q hc.1 hc.2 (by omega)) hc0)) hd0)
      (pow_ne_zero _ (div_ne_zero (poch_q_nonzero Q) (poch_q_nonzero QN)))

#print axioms boundaryNumerator_nonzero
end AdS5CFT4.Localization.DefectIndexTheta
