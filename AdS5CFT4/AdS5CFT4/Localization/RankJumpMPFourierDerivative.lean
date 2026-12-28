import AdS5CFT4.Localization.RankJumpMPFourier
import AdS5CFT4.Localization.RankJumpMPPolynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! True polynomial-inserted characteristic function; the
frequency derivative is an actual L¹ integral obtained by
dominated differentiation, with no formal moment series. -/
noncomputable section
open MeasureTheory Real Complex Polynomial Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpMP
open RankJumpShifted

def polyTransform(odd:Bool)(m:ℕ)(p:ℝ[X])(s:ℝ):ℂ:=
  ∫x:ℝ,((p.eval x*oneWeight odd m x:ℝ):ℂ)*wave s x

def polyKernel(odd:Bool)(m:ℕ)(p:ℝ[X])(s x:ℝ):ℂ:=
  ((p.eval x*oneWeight odd m x:ℝ):ℂ)*wave s x

lemma wave_norm(s x:ℝ):‖wave s x‖=1:=by
  unfold wave
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem kernel_meas(odd:Bool)(m:ℕ)(p:ℝ[X])(s:ℝ):
    Measurable (polyKernel odd m p s):=by
  unfold polyKernel
  apply Measurable.mul
  · exact Complex.continuous_ofReal.measurable.comp (p.continuous.measurable.mul (one_measurable odd m))
  · unfold wave;fun_prop

theorem kernel_I(odd:Bool)(m:ℕ)(p:ℝ[X])(s:ℝ):
    Integrable (polyKernel odd m p s):=by
  apply (polynomial_I odd m p).norm.mono' (kernel_meas odd m p s).aestronglyMeasurable
  filter_upwards with x
  rw [polyKernel,norm_mul,wave_norm,mul_one,Complex.norm_real]

theorem transform_one(odd:Bool)(m:ℕ)(s:ℝ):
    polyTransform odd m 1 s=transform odd m s:=by
  unfold polyTransform transform
  simp

theorem transform_scale(odd:Bool)(m:ℕ)(p:ℝ[X])(r s:ℝ):
    polyTransform odd m (C r*p) s=(r:ℂ)*polyTransform odd m p s:=by
  unfold polyTransform
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [eval_mul,eval_C]
  push_cast;ring

theorem transform_sub(odd:Bool)(m:ℕ)(p q:ℝ[X])(s:ℝ):
    polyTransform odd m (p-q) s=polyTransform odd m p s-polyTransform odd m q s:=by
  unfold polyTransform
  have I:=kernel_I odd m p s
  have J:=kernel_I odd m q s
  unfold polyKernel at I J
  rw [←integral_sub I J]
  apply integral_congr_ae
  filter_upwards with x
  simp only [eval_sub]
  push_cast;ring

theorem kernel_derivative(odd:Bool)(m:ℕ)(p:ℝ[X])(s x:ℝ):
    HasDerivAt (fun t=>polyKernel odd m p t x) (Complex.I*polyKernel odd m (X*p) s x) s:=by
  have E:HasDerivAt (fun t:ℝ=>((t*x:ℝ):ℂ)*Complex.I) ((x:ℂ)*Complex.I) s:=by
    simpa using (((hasDerivAt_id s).mul_const x).ofReal_comp).mul_const Complex.I
  have D:HasDerivAt (fun t=>wave t x) (wave s x*((x:ℂ)*Complex.I)) s:=by
    exact E.cexp
  convert D.const_mul ((p.eval x*oneWeight odd m x:ℝ):ℂ) using 1
  · simp [polyKernel]
  · simp only [polyKernel,eval_mul,eval_X]
    push_cast;ring

theorem measured_derivative(odd:Bool)(m:ℕ)(p:ℝ[X])(s:ℝ):
    HasDerivAt (polyTransform odd m p) (Complex.I*polyTransform odd m (X*p) s) s:=by
  let b:ℝ → ℝ:=fun x=>‖(X*p).eval x*oneWeight odd m x‖
  have B:Integrable b:=(polynomial_I odd m (X*p)).norm
  have V(t x:ℝ):‖Complex.I*polyKernel odd m (X*p) t x‖ ≤ b x:=by
    rw [norm_mul,Complex.norm_I,one_mul,polyKernel,norm_mul,wave_norm,mul_one,Complex.norm_real]
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t x=>polyKernel odd m p t x)
    (F':=fun t x=>Complex.I*polyKernel odd m (X*p) t x)
    (bound:=b)
    (s:=Set.univ) (univ_mem : Set.univ∈𝓝 s)
    (Eventually.of_forall fun t=>(kernel_meas odd m p t).aestronglyMeasurable)
    (kernel_I odd m p s)
    ((kernel_meas odd m (X*p) s).const_mul _).aestronglyMeasurable
    (Eventually.of_forall fun x t _=>V t x)
    B
    (Eventually.of_forall fun x t _=>kernel_derivative odd m p t x)
  change HasDerivAt (fun t=>∫x:ℝ,polyKernel odd m p t x)
    (Complex.I*(∫x:ℝ,polyKernel odd m (X*p) s x)) s
  rw [←integral_const_mul]
  exact H.2

theorem transform_at_zero(odd:Bool)(m:ℕ)(p:ℝ[X]):
    polyTransform odd m p 0=(measured odd m p:ℂ):=by
  unfold polyTransform measured
  simp [wave,←integral_complex_ofReal]

#print axioms measured_derivative
#print axioms transform_at_zero
end AdS5CFT4.Localization.RankJumpMP
