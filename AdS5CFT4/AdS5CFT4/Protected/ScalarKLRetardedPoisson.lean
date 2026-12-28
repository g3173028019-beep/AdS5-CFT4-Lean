import AdS5CFT4.Protected.ScalarKLSubtraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual one-dimensional Poisson/Cauchy approximate identity.
The shifted Lorentzian kernel is obtained by an honest real-affine
Lebesgue Jacobian. Bounded measurable tests continuous at the
selected timelike invariant are handled by dominated convergence,
not a formal Sokhotski–Plemelj delta replacement. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real Filter
open scoped Topology
def poisson(e x:ℝ):ℝ:=e/(x^2+e^2)
lemma poisson_nonneg(e x:ℝ)(he:0<e):0≤poisson e x:=by unfold poisson; positivity
lemma poisson_scale(e s:ℝ)(he:0<e)(f:ℝ→ℝ):
    (∫x:ℝ,f x*poisson e (x-s))=∫t:ℝ,f (s+e*t)*(1+t^2)⁻¹:=by
  let F:ℝ→ℝ:=fun x=>f x*poisson e (x-s)
  have image:(fun t:ℝ=>s+e*t) '' (univ:Set ℝ)=univ:=by
    ext x
    constructor
    · intro _; trivial
    · intro _
      exact ⟨(x-s)/e,mem_univ _,by field_simp [he.ne'];ring⟩
  have A:=integral_image_eq_integral_abs_deriv_smul (s:=univ) (f:=fun t:ℝ=>s+e*t)
    MeasurableSet.univ (fun t _=>((hasDerivAt_id t).const_mul e |>.const_add s).hasDerivWithinAt)
    (by intro x _ y _ H; exact (mul_left_cancel₀ he.ne' (add_left_cancel H))) F
  rw [image,setIntegral_univ,setIntegral_univ] at A
  rw [show (∫x:ℝ,f x*poisson e (x-s))=∫x:ℝ,F x from rfl,A]
  apply integral_congr_ae
  filter_upwards with t
  unfold F poisson
  rw [mul_one,abs_of_pos he,smul_eq_mul,show s+e*t-s=e*t by ring,mul_pow]
  field_simp [he.ne',show 0<1+t^2 by positivity,show 0<e^2*t^2+e^2 by positivity]
  ring
theorem bounded_poisson_limit(f:ℝ→ℝ)(s B:ℝ)(hf:Measurable f)(hc:ContinuousAt f s)(hB:0≤B)
    (bound:∀x,‖f x‖≤B):
    Tendsto (fun e:ℝ=>∫x:ℝ,f x*poisson e (x-s)) (𝓝[>] 0) (𝓝 (π*f s)):=by
  have L: ∫t:ℝ,f s*(1+t^2)⁻¹=π*f s:=by rw [integral_const_mul,integral_univ_inv_one_add_sq,mul_comm]
  rw [←L]
  have H:Tendsto (fun e:ℝ=>∫t:ℝ,f (s+e*t)*(1+t^2)⁻¹) (𝓝[>] 0)
      (𝓝 (∫t:ℝ,f s*(1+t^2)⁻¹)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun t:ℝ=>B*(1+t^2)⁻¹)
    · exact Eventually.of_forall (fun e=>(hf.comp (by fun_prop)).mul (by fun_prop) |>.aestronglyMeasurable)
    · exact Eventually.of_forall (fun e=>Eventually.of_forall fun t=>by
        simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity:(0:ℝ)≤(1+t^2)⁻¹)]
        exact mul_le_mul_of_nonneg_right (bound _) (by positivity))
    · exact integrable_inv_one_add_sq.const_mul B
    · filter_upwards with t
      have J:ContinuousAt (fun e:ℝ=>s+e*t) 0:=by fun_prop
      have K:Tendsto (fun e:ℝ=>s+e*t) (𝓝[>] 0) (𝓝 s):=by simpa using J.tendsto.mono_left nhdsWithin_le_nhds
      exact (hc.tendsto.comp K).mul_const _
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (poisson_scale e s he f).symm
#print axioms poisson_scale
#print axioms bounded_poisson_limit
end AdS5CFT4.Protected.ScalarKL
