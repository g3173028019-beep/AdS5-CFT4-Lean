import AdS5CFT4.Localization.MassWilsonWeakCovariance
import AdS5CFT4.Localization.WilsonChiralFinite
/-! # Independent quadratic-source Ward check on the divided Barnes Hessian
The genuine fixed-t weak scale limit is reduced to the previously
proved radial/center identity in the protected line-primary sector.
The two independent inputs are the measured Barnes determinant and
a real Gaussian tilted Euler identity, not a weak fit of Wilson data.
-/
noncomputable section
open Real MeasureTheory Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson
open MassPairs MassKernel ChiralQuadratic WilsonChiralFinite

theorem centered_pair{N:ℕ}(N0:0<N)(x:cartan N):
    pair 2 x=2*N*Q x:=by
  rw [pair_two,projected N0]
  have H:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  change 2*N*MassRadius.R x-2*(traceX x)^2=_
  field_simp <;> ring

theorem pair_primary{N:ℕ}(N2:2≤N)(x:cartan N):
    pair 2 x-2*N*d N=2*N*sqrt (2*d N)*normal N x:=by
  have N0:0<N:=by omega
  have D:0<d N:=by
    have K:(2:ℝ)≤N:=by exact_mod_cast N2
    unfold d;nlinarith
  rw [centered_pair N0,normal]
  field_simp [sqrt_ne_zero'.mpr (by positivity:0<2*d N)] <;> ring

theorem actual_SU_vacuum{N:ℕ}(N0:0<N)(t:ℝ):
    (∫x:cartan N,traceCircle true t x ∂weylMeasure N)=partition N*wilsonSU N t:=by
  unfold traceCircle
  rw [integral_div,integral_finsetSum _ (fun i _↦mark_int N0 true t i),wilsonSU]
  simp only [oneBody,ite_true,integral_weylMeasure]
  field_simp [(partition_pos N).ne',show (N:ℝ)≠0 by exact_mod_cast N0.ne'] <;> ring

theorem mark_primary_int{N:ℕ}(N2:2≤N)(t:ℝ)(i:Fin N):
    Integrable (fun x:cartan N↦normal N x*oneBody true t x i) (weylMeasure N):=by
  have N0:0<N:=by omega
  have D:0<d N:=by
    have K:(2:ℝ)≤N:=by exact_mod_cast N2
    unfold d;nlinarith
  have S:0<2*(N:ℝ)*sqrt (2*d N):=by positivity
  have I:=weighted_pair_integrable (markTest N0 true t i)
  change Integrable (fun x:cartan N↦oneBody true t x i*pair 2 x) _ at I
  apply ((I.sub ((mark_int N0 true t i).const_mul (2*(N:ℝ)*d N))).div_const (2*N*sqrt (2*d N))).congr
  filter_upwards with x
  have E:=pair_primary N2 x
  dsimp only [Pi.sub_apply]
  apply (div_eq_iff S.ne').2
  linear_combination oneBody true t x i*E

theorem actual_primary_mixed{N:ℕ}(N2:2≤N)(t:ℝ):
    (∫x:cartan N,traceCircle true t x*normal N x ∂weylMeasure N)=partition N*mixed N t:=by
  have N0:0<N:=by omega
  simp only [traceCircle,div_mul_eq_mul_div,sum_mul,integral_div]
  rw [integral_finsetSum _ (fun i _↦(mark_primary_int N2 t i).congr
    (Eventually.of_forall (fun x↦mul_comm _ _)))]
  unfold mixed
  simp only [oneBody,ite_true,mul_comm (exp _)]
  field_simp [(partition_pos N).ne',show (N:ℝ)≠0 by exact_mod_cast N0.ne'] <;> ring

theorem weighted_pair_covariance{N:ℕ}(N2:2≤N)(t:ℝ):
    (∫x:cartan N,traceCircle true t x*pair 2 x ∂weylMeasure N)/
      (∫x:cartan N,traceCircle true t x ∂weylMeasure N)-2*N*d N=
      2*N*t*deriv (fun s↦log (wilsonSU N s)) t:=by
  have N0:0<N:=by omega
  have D:0<d N:=by
    have K:(2:ℝ)≤N:=by exact_mod_cast N2
    unfold d;nlinarith
  have S:0<sqrt (2*d N):=by positivity
  let W:=circleTest N0 true t
  have I:=weighted_pair_integrable W
  have J:=observable_int W
  change Integrable (fun x:cartan N↦traceCircle true t x*pair 2 x) _ at I
  change Integrable (traceCircle (N:=N) true t) _ at J
  have H:(∫x:cartan N,traceCircle true t x ∂weylMeasure N)≠0:=by
    rw [actual_SU_vacuum N0 t];exact (mul_pos (partition_pos N) (positive N0 t)).ne'
  have E:(∫x:cartan N,traceCircle true t x*(pair 2 x-2*N*d N) ∂weylMeasure N)=
    (∫x:cartan N,traceCircle true t x*pair 2 x ∂weylMeasure N)-
    2*N*d N*(∫x:cartan N,traceCircle true t x ∂weylMeasure N):=by
    simp only [mul_sub]
    rw [integral_sub I (J.mul_const _),integral_mul_const]
    ring
  have L:(∫x:cartan N,traceCircle true t x*(pair 2 x-2*N*d N) ∂weylMeasure N)=
      2*N*sqrt (2*d N)*(partition N*mixed N t):=by
    simp_rw [pair_primary N2,show ∀x:cartan N,traceCircle true t x*(2*N*sqrt (2*d N)*normal N x)=
      (2*N*sqrt (2*d N))*(traceCircle true t x*normal N x) by intro;ring,integral_const_mul,actual_primary_mixed N2]
  rw [show (∫x:cartan N,traceCircle true t x*pair 2 x ∂weylMeasure N)/
      (∫x:cartan N,traceCircle true t x ∂weylMeasure N)-2*N*d N=
      ((∫x:cartan N,traceCircle true t x*pair 2 x ∂weylMeasure N)-
        2*N*d N*(∫x:cartan N,traceCircle true t x ∂weylMeasure N))/
        (∫x:cartan N,traceCircle true t x ∂weylMeasure N) by field_simp [H] <;> ring,
    ←E,L,actual_SU_vacuum N0 t]
  have R:=relative N0 t
  unfold ratio at R
  calc
    _=2*N*sqrt (2*d N)*(mixed N t/wilsonSU N t):=by
      field_simp [(partition_pos N).ne',(positive N0 t).ne'] <;> ring
    _=_:=by rw [R];field_simp [S.ne'] <;> ring

theorem actual_weak_SU{N:ℕ}(N2:2≤N)(t:ℝ):
    Tendsto (fun s:ℝ↦circleMixed (by omega:0<N) true s t/s^2) (𝓝[≠] 0)
      (𝓝 (12*N*moment 3*t*deriv (fun u↦log (wilsonSU N u)) t)):=by
  have T:=weak_circle_covariance (by omega:0<N) true t
  change Tendsto _ _ (𝓝 (6*moment 3*((∫x,traceCircle true t x*pair 2 x ∂weylMeasure N)/
    (∫x,traceCircle true t x ∂weylMeasure N)-2*N*d N))) at T
  rw [weighted_pair_covariance N2 t] at T
  convert T using 1
  ring

#print axioms weighted_pair_covariance
#print axioms actual_weak_SU
end AdS5CFT4.Localization.MassWilson
