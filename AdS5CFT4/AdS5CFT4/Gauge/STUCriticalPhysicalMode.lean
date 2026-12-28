import AdS5CFT4.Gauge.STUCriticalExponents
import AdS5CFT4.Gauge.STUCriticalZeroMetric
/-! Evaluate the fixed-energy diffusion coefficient on a state at
specified physical temperature, not at fixed T when varying charge.
The actual separated long-wavelength mode satisfies ordinary
conservation and the independently normalized Landau gradient law.
This is not a claim about the full coupled bulk QNM spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real
def H0AtT(T x:ℝ):ℝ:=fixedT_h T x*sqrt (root x)
theorem fixedE_at_T(T x:ℝ):fixedE_h (H0AtT T x) x=fixedT_h T x:=by
  unfold fixedE_h H0AtT
  field_simp [sqrt_ne_zero'.mpr (root_pos x)]
theorem physical_diffusionT {G T:ℝ}(gp:0<G)(tp:0<T)(x:ℝ):
    diffusion G (H0AtT T x) x=diffusionT T x:=by
  rw [actual_fixedE_diffusion gp (by unfold H0AtT;positivity [(actual_fixed_temperature tp x).1,root_pos x]),fixedE_at_T]
  rfl
theorem modeCharge_z(D k a t z:ℝ):
    HasDerivAt (modeCharge D k a t) (-k*a*exp (-D*k^2*t)*sin (k*z)) z:=by
  unfold modeCharge
  apply (((hasDerivAt_id' z).const_mul k).cos.const_mul (a*exp (-D*k^2*t))).congr_deriv
  ring
theorem measured_constitutive(G H0 x k a t z:ℝ):
    modeCurrent (diffusion G H0 x) k a t z= -sigmaQ G (fixedE_h H0 x) x*temp (fixedE_h H0 x) x*
      fixedE_susc G H0 x*deriv (modeCharge (diffusion G H0 x) k a t) z:=by
  rw [(modeCharge_z _ _ _ _ _).deriv]
  unfold modeCurrent diffusion
  ring
theorem decaying_mode {G T x k t:ℝ}(gp:0<G)(tp:0<T)(hx:x^2<2)(ht:0≤t):
    exp (-(diffusion G (H0AtT T x) x)*k^2*t)≤1:=by
  have H:0<H0AtT T x:=by unfold H0AtT;positivity [(actual_fixed_temperature tp x).1,root_pos x]
  have D:0<diffusion G (H0AtT T x) x:=(diffusion_sign gp H x).1.mpr hx
  exact exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_nonneg D.le (sq_nonneg k)) ht])
#print axioms physical_diffusionT
#print axioms measured_constitutive
#print axioms decaying_mode
end AdS5CFT4.Gauge.STUCritical
