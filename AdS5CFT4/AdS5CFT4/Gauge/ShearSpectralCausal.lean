import AdS5CFT4.Gauge.ShearSpectralAbelKernel
import Mathlib.MeasureTheory.Integral.Prod
/-! # Abel dispersion identity from an actual causal time representation
A real causal non-contact kernel is L¹ with a finite first absolute
time moment; no sign is imposed on δρ. The damped integral/limit
follows by absolute Fubini, not by assuming a frequency sum rule. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Causal
open Filter Real Set MeasureTheory
open scoped Topology
structure Kernel (k:ℝ→ℝ):Prop where
  meas : Measurable k
  finite : Integrable k μ
  timeMoment : Integrable (fun t=>|t| *|k t|) μ
def rho (k:ℝ→ℝ) (ω:ℝ):= -(∫t,k t*sin (t*ω) ∂μ)
def eucl (k:ℝ→ℝ) (contact Q:ℝ):=contact+∫t,damp Q t*k t ∂μ
def damped (k:ℝ→ℝ) (a ω:ℝ):=damp a ω*rho k ω/ω
theorem all_sine_bound (a t x:ℝ):‖sineK a t x‖≤|t| *damp a x:=by
  by_cases h:x=0
  · simp [h,sineK,damp]
  · unfold sineK damp;rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (exp_pos _)];apply (div_le_iff₀ (abs_pos.mpr h)).mpr
    have e:=Real.abs_sin_le_abs (x:=t*x);rw [abs_mul] at e
    exact (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans_eq (by ring)
theorem absolute_fubini {k:ℝ→ℝ} (K:Kernel k) {a:ℝ} (h:0<a):
    Integrable (fun z:ℝ×ℝ=>sineK a z.2 z.1*k z.2) (μ.prod μ):=by
  apply ((damp_int h).mul_prod K.timeMoment).mono'
  · have m:Measurable (fun z:ℝ×ℝ=>k z.2):=K.meas.comp measurable_snd
    have D:Measurable (fun z:ℝ×ℝ=>damp a z.1):=Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)
    have S:Measurable (fun z:ℝ×ℝ=>Real.sin (z.2*z.1)):=Real.continuous_sin.measurable.comp (measurable_snd.mul measurable_fst)
    exact (((D.mul S).div measurable_fst).mul m).aestronglyMeasurable
  · filter_upwards with z;change ‖sineK a z.2 z.1*k z.2‖≤damp a z.1*(|z.2| *|k z.2|)
    rw [norm_mul,Real.norm_eq_abs (k z.2)]
    exact (mul_le_mul_of_nonneg_right (all_sine_bound a z.2 z.1) (abs_nonneg _)).trans_eq (by ring)
private theorem rho_pull (k:ℝ→ℝ) (a ω:ℝ):damped k a ω= -(∫ t,sineK a t ω*k t ∂μ):=by
  have f:(fun t=>sineK a t ω*k t)=(fun t=>(damp a ω/ω)*(k t*sin (t*ω))):=by funext t;unfold sineK;ring
  unfold damped rho;rw [f,integral_const_mul];ring
theorem exact_abel {k:ℝ→ℝ} (K:Kernel k) {a:ℝ} (h:0<a):
    Integrable (damped k a) μ ∧ (∫ω,damped k a ω ∂μ)= -(∫t,k t*arctan (t/a) ∂μ):=by
  have i:=absolute_fubini K h
  have e:damped k a=(fun ω=> -(∫t,sineK a t ω*k t ∂μ)):=funext (rho_pull k a)
  rw [e];constructor
  · exact i.integral_prod_left.neg
  · rw [integral_neg];congr 1
    rw [integral_integral_swap (f:=fun ω t=>sineK a t ω*k t) i]
    apply integral_congr_ae;filter_upwards with t;rw [integral_mul_const,damped_sine h];ring
theorem laplace_infty {k:ℝ→ℝ} (K:Kernel k) (c:ℝ):
    Tendsto (eucl k c) atTop (𝓝 c) ∧ eucl k c 0=c+∫t,k t ∂μ:=by
  have M:∀ᶠ q:ℝ in atTop,AEStronglyMeasurable (fun t=>damp q t*k t) μ:=by
    filter_upwards with q;exact ((show Measurable (damp q) by unfold damp;fun_prop).mul K.meas).aestronglyMeasurable
  have B:∀ᶠ q:ℝ in atTop,∀ᵐt ∂μ,‖damp q t*k t‖≤|k t|:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q qp;filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    change ‖exp (-q*t)*k t‖≤|k t|
    rw [norm_mul,Real.norm_eq_abs (k t),Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply mul_le_of_le_one_left (abs_nonneg _);apply exp_le_one_iff.mpr;have t0:0<t:=h;nlinarith [mul_pos qp t0]
  have P:∀ᵐt ∂μ,Tendsto (fun q:ℝ=>damp q t*k t) atTop (𝓝 (0:ℝ)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h;have T:0<t:=h
    have e:=tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const T)
    simpa [damp,Function.comp_def,neg_mul] using e.mul_const (k t)
  have L:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun t=>|k t|) M B K.finite.abs P
  constructor
  · unfold eucl;simpa using L.const_add c
  · simp [eucl,damp]
theorem abel_limit {k:ℝ→ℝ} (K:Kernel k):
    Tendsto (fun q:ℝ=>2/π*(∫ω,damped k (1/q) ω ∂μ)) atTop (𝓝 (-(∫t,k t ∂μ))):=by
  have M:∀ᶠ q:ℝ in atTop,AEStronglyMeasurable (fun t=>k t*arctan (q*t)) μ:=by
    filter_upwards with q;exact (K.meas.mul (by fun_prop)).aestronglyMeasurable
  have B:∀ᶠ q:ℝ in atTop,∀ᵐt ∂μ,‖k t*arctan (q*t)‖≤π/2*|k t|:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q qp;filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (T:0<t)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (arctan_nonneg.mpr (mul_pos qp T).le)]
    exact (mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le (abs_nonneg _)).trans_eq (mul_comm _ _)
  have P:∀ᵐt ∂μ,Tendsto (fun q:ℝ=>k t*arctan (q*t)) atTop (𝓝 (k t*(π/2))):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    exact ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_mul_const (show 0<t from h))).const_mul _
  have D:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun t=>π/2*|k t|) M B (K.finite.abs.const_mul (π/2)) P
  have V:=D.neg.const_mul (2/π);rw [integral_mul_const] at V
  convert V.congr' (show (fun q:ℝ=>2/π*(-∫t,k t*arctan (q*t) ∂μ))=ᶠ[atTop] (fun q=>2/π*∫ω,damped k (1/q) ω ∂μ) from by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q h;rw [(exact_abel K (one_div_pos.mpr h)).2];simp [div_eq_mul_inv,mul_comm]) using 2 <;>field_simp [pi_ne_zero] <;>ring
#print axioms exact_abel
#print axioms abel_limit
end AdS5CFT4.Gauge.ShearSpectral.Causal
