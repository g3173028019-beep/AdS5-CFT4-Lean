import AdS5CFT4.Moduli.D3GradientMehler
import AdS5CFT4.Moduli.D3MagneticInitial
/-! Distributional delta initial data of the true mixed-root
one-dimensional oscillator kernel, for arbitrary initial
point y. Evaluate the actual Gaussian change of variables,
not just the local diagonal normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real MeasureTheory Filter Set
open scoped Topology
def oscScale(b t:ℝ):ℝ:=scale (2*b) t
def oscCenter(b t y:ℝ):ℝ:=y/cosh (2*b*t)
def oscResidual(b t:ℝ):ℝ:=b*sinh (2*b*t)/(2*cosh (2*b*t))
theorem scale_osc_pos {b t:ℝ}(bp:0<b)(tp:0<t):0<oscScale b t:=by
  unfold oscScale scale;positivity
theorem width_scale {b t:ℝ}(bp:0<b)(tp:0<t):
    oscWidth b t*(oscScale b t)^2=1:=by
  unfold oscWidth oscScale width scale
  rw [sq_sqrt (by positivity)]
  field_simp [bp.ne',(cosh_pos (2*b*t)).ne',(sinh_pos_iff.mpr (by positivity:0<2*b*t)).ne']
theorem amp_scale_osc {b t:ℝ}(bp:0<b)(tp:0<t):
    oscAmp b t*oscScale b t=1/sqrt (π*cosh (2*b*t)):=by
  have hA:0<amp (2*b) t:=by unfold amp;positivity
  have s:=scale_osc_pos bp tp
  have E:(oscAmp b t*oscScale b t)^2=(1/sqrt (π*cosh (2*b*t)))^2:=by
    unfold oscAmp oscScale scale amp
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),div_pow,sq_sqrt (by positivity)]
    field_simp [bp.ne',pi_pos.ne',(cosh_pos (2*b*t)).ne',(sinh_pos_iff.mpr (by positivity:0<2*b*t)).ne']
  have J:|oscAmp b t*oscScale b t|=|1/sqrt (π*cosh (2*b*t))|:=(sq_eq_sq_iff_abs_eq_abs _ _).mp E
  rwa [abs_of_nonneg (show 0≤oscAmp b t*oscScale b t by unfold oscAmp;positivity),
    abs_of_nonneg (show 0≤1/sqrt (π*cosh (2*b*t)) by positivity)] at J
theorem center_cross {b t:ℝ}(bp:0<b)(tp:0<t)(y:ℝ):
    2*oscWidth b t*oscCenter b t y=oscCross b t*y:=by
  unfold oscWidth oscCenter oscCross width
  field_simp [(cosh_pos (2*b*t)).ne',(sinh_pos_iff.mpr (by positivity:0<2*b*t)).ne']
  ring
theorem residual_identity {b t:ℝ}(bp:0<b)(tp:0<t)(y:ℝ):
    oscWidth b t*(oscCenter b t y)^2-oscCross b t*(oscCenter b t y)*y+oscWidth b t*y^2=
      oscResidual b t*y^2:=by
  unfold oscWidth oscCenter oscResidual oscCross width
  have E:=cosh_sq_sub_sinh_sq (2*b*t)
  have sh:0<sinh (2*b*t):=sinh_pos_iff.mpr (by positivity)
  have ch:=cosh_pos (2*b*t)
  generalize hs:sinh (2*b*t)=S at E sh ⊢
  generalize hc:cosh (2*b*t)=C at E ch ⊢
  field_simp [sh.ne',ch.ne']
  linear_combination (4*y^2)*E
theorem exact_osc_rescale {b t:ℝ}(bp:0<b)(tp:0<t)(y z:ℝ):
    oscKernel b t (oscScale b t*z+oscCenter b t y) y=
      oscAmp b t*exp (-(oscResidual b t)*y^2)*exp (-z^2):=by
  unfold oscKernel
  rw [mul_assoc (oscAmp b t),←exp_add]
  congr 2
  linear_combination -z^2*(width_scale bp tp)-oscScale b t*z*(center_cross bp tp y)-
    residual_identity bp tp y
theorem oscillator_change_variables {b t:ℝ}(bp:0<b)(tp:0<t)(y:ℝ)(f:ℝ→ℝ):
    (∫x:ℝ,oscKernel b t x y*f x)=
      exp (-oscResidual b t*y^2)/sqrt (π*cosh (2*b*t))*
      ∫z:ℝ,exp (-z^2)*f (oscScale b t*z+oscCenter b t y):=by
  let g(x:ℝ):ℝ:=oscKernel b t x y*f x
  have sc:=scale_osc_pos bp tp
  have E:=Measure.integral_comp_smul_of_nonneg volume (fun x:ℝ=>g (x+oscCenter b t y)) (oscScale b t) (hR:=sc.le)
  simp only [Module.finrank_self,pow_one,smul_eq_mul,integral_add_right_eq_self] at E
  unfold g at E
  simp_rw [exact_osc_rescale bp tp y] at E
  have E':oscAmp b t*exp (-oscResidual b t*y^2)*
      (∫z:ℝ,exp (-z^2)*f (oscScale b t*z+oscCenter b t y))=
      (oscScale b t)⁻¹*(∫x:ℝ,oscKernel b t x y*f x):=by
    convert E using 1
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    ring
  have E'' := congrArg (fun k:ℝ=>oscScale b t*k) E'
  rw [←mul_assoc (oscScale b t) (oscScale b t)⁻¹, mul_inv_cancel₀ sc.ne',one_mul] at E''
  rw [←E'']
  calc _=(oscAmp b t*oscScale b t)*exp (-oscResidual b t*y^2)*
      ∫z:ℝ,exp (-z^2)*f (oscScale b t*z+oscCenter b t y):=by ring
    _=_:=by rw [amp_scale_osc bp tp];ring
theorem oscillator_delta {b:ℝ}(bp:0<b)(y:ℝ)(f:ℝ→ℝ)(hf:Continuous f)(A:ℝ)(bd:∀x,|f x|≤A):
    Tendsto (fun t:ℝ=>∫x:ℝ,oscKernel b t x y*f x) (𝓝[>]0) (𝓝 (f y)):=by
  let G(t z:ℝ):ℝ:=exp (-z^2)*f (oscScale b t*z+oscCenter b t y)
  have sc:Continuous (oscScale b):=by unfold oscScale scale;fun_prop (disch:=first | positivity | intro x;positivity)
  have ce:Continuous (fun t=>oscCenter b t y):=by unfold oscCenter;fun_prop (disch:=first | positivity | intro x;positivity)
  have tG:Tendsto (fun t=>∫z:ℝ,G t z) (𝓝[>]0) (𝓝 (∫z:ℝ,exp (-z^2)*f y)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun z=>exp (-z^2)*A)
    · exact Eventually.of_forall fun t=>(show Continuous (G t) by dsimp [G];fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun t=>Eventually.of_forall fun z=>by
        unfold G
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_left (bd _) (exp_pos _).le
    · exact (integrable_exp_neg_mul_sq (by norm_num:0<(1:ℝ))).mul_const A |>.congr
        (Filter.Eventually.of_forall (fun x=>by ring_nf))
    · filter_upwards with z
      have c:Continuous (fun t=>G t z):=by
        unfold G
        exact continuous_const.mul (hf.comp ((sc.mul continuous_const).add ce))
      have L:=c.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi 0)
      have E:G 0 z=exp (-z^2)*f y:=by
        unfold G oscScale scale oscCenter
        simp
      change Tendsto _ _ (𝓝 (G 0 z)) at L
      rwa [E] at L
  rw [integral_mul_const,show (∫z:ℝ,exp (-z^2))=sqrt π by simpa using integral_gaussian 1] at tG
  have C:Continuous (fun t=>exp (-oscResidual b t*y^2)/sqrt (π*cosh (2*b*t))):=by
    unfold oscResidual
    fun_prop (disch:=first | positivity | intro x;positivity)
  have P:=C.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi 0)
  have E:exp (-oscResidual b 0*y^2)/sqrt (π*cosh (2*b*0))=1/sqrt π:=by simp [oscResidual]
  change Tendsto _ _ (𝓝 (exp (-oscResidual b 0*y^2)/sqrt (π*cosh (2*b*0)))) at P
  rw [E] at P
  have L:=P.mul tG
  rw [show (1/sqrt π)*(sqrt π*f y)=f y by field_simp [(sqrt_pos.mpr pi_pos).ne']] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with t tp
  exact (oscillator_change_variables bp tp y f).symm
#print axioms oscillator_change_variables
#print axioms oscillator_delta
end AdS5CFT4.Moduli.Schwinger
