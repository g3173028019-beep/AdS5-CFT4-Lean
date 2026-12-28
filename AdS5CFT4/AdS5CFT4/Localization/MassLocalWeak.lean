import AdS5CFT4.Localization.MassLocalPolynomial
import AdS5CFT4.Localization.MassWilsonWeakWard
/-! # Genuine weak Barnes scale of arbitrary signed chiral insertion
The original unbounded integral is dominated for both signs of each
finite-color polynomial, including the squared normal-ordered primary.
The finite-rank covariance reduces to a measured quadratic Cartan
insertion, not a fit of low-rank or low-degree chiral data.
-/
noncomputable section
open Real MeasureTheory Filter Finset Set MvPolynomial
open scoped Topology
namespace AdS5CFT4.Localization.MassLocal
open MassWilson MassPairs MassKernel MassHessian MassAction

theorem signed_pair_int{N:ℕ}(A:Signed N):
    Integrable (fun x↦A.f x*pair 2 x) (weylMeasure N):=by
  apply (weighted_pair_integrable (major A)).mono' (A.meas.mul (by unfold pair;fun_prop)).aestronglyMeasurable
  filter_upwards with x
  change ‖A.f x*pair 2 x‖≤(major A).w x*pair 2 x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pair_nonnegative x)]
  exact mul_le_mul_of_nonneg_right (show |A.f x|≤|A.f x|+1 by linarith) (pair_nonnegative x)

theorem signed_weighted_limit{N:ℕ}(A:Signed N):
    Tendsto (fun s:ℝ↦(∫x,A.f x*MassAction.insert s x ∂weylMeasure N)/s^2)
      (𝓝[≠] 0) (𝓝 (6*moment 3*(∫x,A.f x*pair 2 x ∂weylMeasure N))):=by
  have M:0≤moment 3:=MassEnvelope.moment_nn _
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=weylMeasure N)
    (l:=(𝓝[≠] (0:ℝ))) (F:=fun s:ℝ↦fun x:cartan N↦A.f x*(MassAction.insert s x/s^2))
    (f:=fun x↦A.f x*(6*moment 3*pair 2 x))
    (fun x↦6*moment 3*((major A).w x*pair 2 x)) ?_ ?_
    ((weighted_pair_integrable (major A)).const_mul _) ?_
  · have E:(fun s:ℝ↦∫x,A.f x*(MassAction.insert s x/s^2) ∂weylMeasure N)=
      fun s↦(∫x,A.f x*MassAction.insert s x ∂weylMeasure N)/s^2:=by
      funext s
      simp_rw [←mul_div_assoc]
      rw [integral_div]
    have J:(∫x,A.f x*(6*moment 3*pair 2 x) ∂weylMeasure N)=
        6*moment 3*(∫x,A.f x*pair 2 x ∂weylMeasure N):=by
      simp_rw [show ∀x:cartan N,A.f x*(6*moment 3*pair 2 x)=6*moment 3*(A.f x*pair 2 x) by intro;ring,integral_const_mul]
    rwa [E,J] at H
  · exact Eventually.of_forall (fun s↦(A.meas.mul ((show Measurable (MassAction.insert s (N:=N)) by
      unfold MassAction.insert gap;fun_prop).div_const _)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Eventually.of_forall (fun x↦by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg (insert_nonnegative s x) (sq_nonneg s))]
      have E:MassAction.insert s x/s^2≤6*moment 3*pair 2 x:=
        (div_le_iff₀ (sq_pos_of_ne_zero hs)).2 (by linarith only [(MassPerturbation.point_bounds x s).2.1])
      calc
        _≤(major A).w x*(6*moment 3*pair 2 x):=mul_le_mul
          (show |A.f x|≤|A.f x|+1 by linarith) E
          (div_nonneg (insert_nonnegative s x) (sq_nonneg s)) ((major A).positive x).le
        _=_:=by ring)
  · exact Eventually.of_forall (fun x↦(curvature_scaled_point x).const_mul (A.f x))

theorem measured_read{N:ℕ}(p:Poly N):measuredMoment p=MatrixStein.W p:=
  (MatrixStein.measured p).symm

theorem weak_local_covariance{N:ℕ}(N0:0<N)(p:Poly N):
    Tendsto (fun s:ℝ↦localCurvature p s/s^2) (𝓝[≠] 0)
      (𝓝 (12*N*moment 3*(MatrixStein.W (p*ChiralQuadratic.poly N)-
        ChiralQuadratic.d N*MatrixStein.W p))) :=by
  let A:=polynomial p
  have U:=MassPerturbation.leading N0
  simp only [log_mass_hessian] at U
  have V:=((signed_weighted_limit A).div_const (partition N)).sub (U.const_mul (expectation0 A))
  have L:(fun s:ℝ↦localCurvature p s/s^2)=
      (fun s↦(∫x,A.f x*MassAction.insert s x ∂weylMeasure N)/s^2/partition N-
      expectation0 A*(response N s/s^2)):=by
    funext s
    unfold localCurvature curvatureCov
    change ((∫x,A.f x*MassAction.insert s x ∂weylMeasure N)/partition N-expectation0 A*response N s)/s^2=_
    ring
  have E:(∫x,A.f x*pair 2 x ∂weylMeasure N)=
      2*N*(∫x:cartan N,eval x (p*ChiralQuadratic.poly N) ∂weylMeasure N):=by
    simp only [polynomial,A,map_mul,ChiralQuadratic.actual N0]
    simp_rw [centered_pair N0,show ∀x:cartan N,eval x p*(2*N*ChiralQuadratic.Q x)=
      2*N*(eval x p*ChiralQuadratic.Q x) by intro;ring,integral_const_mul]
  rw [L]
  convert V using 1
  rw [E,show expectation0 A=MatrixStein.W p from measured_read p,MatrixStein.measured (p*ChiralQuadratic.poly N)]
  unfold ChiralQuadratic.d
  ring

#print axioms weak_local_covariance
end AdS5CFT4.Localization.MassLocal
