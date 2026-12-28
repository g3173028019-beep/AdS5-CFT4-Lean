import AdS5CFT4.Localization.ClassicalRootSpectral
import AdS5CFT4.Localization.ParityPlanarPair
/-! Actual planar orientifold normalization of the original B/C/D
zero-instanton integrated correlator. At s_N=u/√(2N), the pair part
G/(2N²) has exactly the ordinary A-series double-semicircle result.
The extra axis roots contribute only O(1/N) even at fixed real u
without a finite-order weak-coupling truncation. -/
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open SelectedJoint MassStrong MassLaplacianKernel
def scaledSource(n:ℕ)(u:ℝ):ℝ:=u*scale2 (n+2)
def axisMean(n k:ℕ)(u:ℝ):ℝ:=
  (∫z:ℝ,axisTest k (scaledSource n u) z*kernel (occ (n+2) k) z z ∂stdGaussian)/(n+2:ℝ)^2
lemma axis_abs_bound(n k:ℕ)(u:ℝ):|axisMean n k u|≤jBound/(n+2:ℝ):=by
  let f:=axisTest k (scaledSource n u)
  let ν:=occ (n+2) k
  have F:Measurable f:=test_meas _
  have D(z:ℝ):|f z|≤jBound:=J_uniform_bound _
  have I:Integrable (fun z:ℝ↦f z*kernel ν z z) stdGaussian:=by
    apply ((kernel_diag_integrable ν).const_mul jBound).mono'
      (F.mul (kernel_diag_meas ν)).aestronglyMeasurable
    filter_upwards with x
    change ‖f x*kernel ν x x‖≤jBound*kernel ν x x
    rw [norm_eq_abs,abs_mul,abs_of_nonneg (kernel_diag_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (D _) (kernel_diag_nonneg _ _)
  have H:|∫z:ℝ,f z*kernel ν z z ∂stdGaussian|≤jBound*(n+2:ℝ):=by
    apply abs_integral_le_integral_abs.trans
    have Q:=integral_mono I.norm ((kernel_diag_integrable ν).const_mul jBound) (fun x↦by
      change ‖f x*kernel ν x x‖≤jBound*kernel ν x x
      rw [norm_eq_abs,abs_mul,abs_of_nonneg (kernel_diag_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (D _) (kernel_diag_nonneg _ _))
    rw [integral_const_mul,one_mass n ν (occ_injective _ _)] at Q
    push_cast at Q
    exact Q
  change |(∫z:ℝ,f z*kernel ν z z ∂stdGaussian)/(n+2:ℝ)^2|≤_
  rw [abs_div,abs_of_nonneg (sq_nonneg (n+2:ℝ))]
  apply (div_le_iff₀ (by positivity:(0:ℝ)<(n+2:ℝ)^2)).mpr
  convert H using 1
  field_simp
  <;> ring
lemma axisMean_limit(k:ℕ)(u:ℝ):Tendsto (fun n:ℕ↦axisMean n k u) atTop (𝓝 0):=by
  have L:=inverse_rank_limit jBound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L.neg L
    (Filter.Eventually.of_forall (fun n↦(abs_le.mp (axis_abs_bound n k u)).1))
    (Filter.Eventually.of_forall (fun n↦(abs_le.mp (axis_abs_bound n k u)).2))
lemma observed_scaled(n k:ℕ)(u:ℝ):
    observed n (occ (n+2) k) (fun p↦test (scaledSource n u) (p.1-p.2))/(n+2:ℝ)^2=
      pairMean n (parity k) u:=by
  let s:=scaledSource n u
  rw [observed_kernel n _ (occ_injective _ _) _ (SelectedJoint.gap_admissible _ _ (test_meas s) (testBound_nonneg s) (test_bound s))]
  have E(p:ℝ×ℝ):test s (p.1-p.2)=scaledPairTest n u p:=by
    unfold s test scaledSource scaledPairTest planarTest scaleMap
    rw [show u*scale2 (n+2)*(p.1-p.2)=u*(scale2 (n+2)*p.1-scale2 (n+2)*p.2) by ring]
  have I:(∫p:ℝ×ℝ,test s (p.1-p.2)*pair (occ (n+2) k) p.1 p.2 ∂stdGaussian.prod stdGaussian)=
      ∫p:ℝ×ℝ,scaledPairTest n u p*pair (occ (n+2) k) p.1 p.2 ∂stdGaussian.prod stdGaussian:=
    integral_congr_ae (Filter.Eventually.of_forall (fun p↦congrArg (fun c:ℝ↦c*pair (occ (n+2) k) p.1 p.2) (E p)))
  exact congrArg (fun x:ℝ↦x/(n+2:ℝ)^2) I
lemma actual_axis_scaled(n k:ℕ)(u:ℝ):
    oneObserved (occ (n+2) k) (axisTest k (scaledSource n u))/(n+2:ℝ)^2=axisMean n k u:=by
  unfold axisTest axisMean
  rw [actual_one n _ (occ_injective _ _) _ (test_meas _) (testBound_nonneg _) (test_bound _)]
  rfl
theorem normalized_G_exact(n k:ℕ)(K:k≤2)(u:ℝ):
    G (n+2) k (scaledSource n u)/(2*(n+2:ℝ)^2)=
      pairMean n (parity k) u+(if k=0 then 0 else axisMean n k u):=by
  rw [G_observed n k K,←observed_scaled,←actual_axis_scaled]
  by_cases K0:k=0 <;>simp [K0] <;>field_simp <;>ring
theorem actual_classical_planar(k:ℕ)(K:k≤2)(u:ℝ):
    Tendsto (fun n:ℕ↦G (n+2) k (scaledSource n u)/(2*(n+2:ℝ)^2)) atTop
      (𝓝 (PlanarGap.average (fun z↦J (u*z)))):=by
  simp_rw [normalized_G_exact _ _ K]
  have P:=pairMean_limit (parity k) (parity_le k) u
  by_cases K0:k=0
  · simpa [K0] using P
  · simpa [K0,add_zero] using P.add (axisMean_limit k u)
lemma scale_actual_a(n k:ℕ)(u:ℝ):
    4*hEff (n+2) k*(scaledSource n u)^2=
      4*u^2*(1+((k:ℝ)^2-2)/(2*(n+2:ℝ))) :=by
  unfold scaledSource hEff
  have H:=scale2_sq (N:=n+2) (by omega)
  have S:(scale2 (n+2))^2=(2*(n+2:ℝ))⁻¹:=by
    rw [←one_div]
    apply (eq_div_iff (show (2*(n+2:ℝ))≠0 by positivity)).2
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using H
  rw [mul_pow,S]
  push_cast
  field_simp
  <;>ring
#print axioms actual_classical_planar
end AdS5CFT4.Localization.ClassicalRootMass
