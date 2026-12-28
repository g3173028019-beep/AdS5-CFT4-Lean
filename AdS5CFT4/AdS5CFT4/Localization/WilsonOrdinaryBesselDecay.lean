import AdS5CFT4.Localization.WilsonOrdinaryBessel
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
/-! True ordinary Bessel decay from Riemann–Lebesgue, including
the integrable singular arcsine endpoints. The real and imaginary
representatives used here have the same original measure, not a
formal stationary-phase asymptotic. -/
noncomputable section
open Real MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace AdS5CFT4.Localization.WilsonOrdinaryBessel

def phaseMoment(f:ℝ→ℝ)(x:ℝ):ℂ:=∫y,Complex.exp ((↑(x*y):ℂ)*Complex.I)*(f y:ℂ) ∂m
lemma phase_integrable(f:ℝ→ℝ)(M:Measurable f)(F:Integrable f m)(x:ℝ):
    Integrable (fun y↦Complex.exp ((↑(x*y):ℂ)*Complex.I)*(f y:ℂ)) m:=by
  refine F.abs.mono' (show AEStronglyMeasurable _ _ from
    (show Measurable (fun y:ℝ↦Complex.exp ((↑(x*y):ℂ)*Complex.I)*(f y:ℂ)) from by fun_prop).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul,norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
theorem phase_re(f:ℝ→ℝ)(M:Measurable f)(F:Integrable f m)(x:ℝ):
    (phaseMoment f x).re=∫y,f y*Real.cos (x*y) ∂m:=by
  unfold phaseMoment
  have H:=integral_re (phase_integrable f M F x)
  simp only [RCLike.re_to_complex] at H
  rw [←H]
  apply integral_congr_ae
  filter_upwards with y
  simp only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.exp_re,Complex.I_re,Complex.I_im,zero_mul,mul_one,Complex.mul_im,add_zero,Real.exp_zero,one_mul]
  ring
theorem phase_im(f:ℝ→ℝ)(M:Measurable f)(F:Integrable f m)(x:ℝ):
    (phaseMoment f x).im=∫y,f y*Real.sin (x*y) ∂m:=by
  unfold phaseMoment
  have H:=integral_im (phase_integrable f M F x)
  simp only [RCLike.im_to_complex] at H
  rw [←H]
  apply integral_congr_ae
  filter_upwards with y
  simp only [RCLike.im_to_complex,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
    Complex.exp_im,Complex.I_re,Complex.I_im,zero_mul,mul_one,Complex.mul_re,sub_zero,Real.exp_zero,one_mul,add_zero]
  ring
theorem phase_decay(f:ℝ→ℝ):Tendsto (phaseMoment f) atTop (𝓝 0):=by
  let F:ℝ→ℂ:=(Ioo (-1:ℝ) 1).indicator (fun y↦(f y:ℂ))
  have D:Tendsto (fun x:ℝ↦ -(x/(2*π))) atTop (cocompact ℝ):=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))).mono_right atBot_le_cocompact
  have T:=(Real.tendsto_integral_exp_smul_cocompact F).comp D
  apply T.congr'
  filter_upwards with x
  change (∫y:ℝ,𝐞 (-(y*(-(x/(2*π))))) • F y)=phaseMoment f x
  have E:(fun y:ℝ↦𝐞 (-(y*(-(x/(2*π))))) • F y)=
      (Ioo (-1:ℝ) 1).indicator (fun y↦Complex.exp ((↑(x*y):ℂ)*Complex.I)*(f y:ℂ)):=by
    ext y
    by_cases Y:y∈Ioo (-1:ℝ) 1
    · simp only [F,indicator_of_mem Y,Circle.smul_def,Real.fourierChar_apply]
      congr 2
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]
      <;>ring
    · simp [F,Y]
  rw [E,integral_indicator measurableSet_Ioo]
  rfl
theorem J0_decay:Tendsto J0 atTop (𝓝 0):=by
  have H:=Complex.continuous_re.continuousAt.tendsto.comp (phase_decay w)
  change Tendsto (fun x↦(phaseMoment w x).re) atTop (𝓝 (0:ℂ).re) at H
  rw [Complex.zero_re] at H
  apply H.congr'
  filter_upwards with x
  exact phase_re w w_meas w_L1 x
theorem J1_decay:Tendsto J1 atTop (𝓝 0):=by
  let f:=fun y:ℝ↦w y*y
  have F:Measurable f:=w_meas.mul measurable_id
  have E:Integrable f m:=test_L1 (fun y↦y) measurable_id (fun _ Y↦abs_y Y)
  have H:=Complex.continuous_im.continuousAt.tendsto.comp (phase_decay f)
  change Tendsto (fun x↦(phaseMoment f x).im) atTop (𝓝 (0:ℂ).im) at H
  rw [Complex.zero_im] at H
  apply H.congr'
  filter_upwards with x
  rw [phase_im f F E x,J1]
  apply integral_congr_ae
  filter_upwards with y
  unfold f
  ring
#print axioms J0_decay
#print axioms J1_decay
end AdS5CFT4.Localization.WilsonOrdinaryBessel
