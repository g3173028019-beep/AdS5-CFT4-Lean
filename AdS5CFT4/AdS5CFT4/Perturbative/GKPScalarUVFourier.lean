import AdS5CFT4.Perturbative.GKPScalarUVSubtraction
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! Riemann–Lebesgue for the genuine L¹ subtracted positive-half-line
vacuum density. Extend by zero only, preserving real cosine and sine
readouts and the phase's original Fourier convention. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
set_option backward.isDefEq.respectTransparency false

def uvFourier(f:ℝ→ℝ)(u:ℝ):ℂ:=
  ∫t in Ioi (0:ℝ),Complex.exp ((u*t:ℝ)*Complex.I)*(f t:ℂ)

theorem uvFourier_L1{f:ℝ→ℝ}(H:IntegrableOn f (Ioi 0))(u:ℝ):
    IntegrableOn (fun t:ℝ=>Complex.exp ((u*t:ℝ)*Complex.I)*(f t:ℂ)) (Ioi 0):=by
  apply H.norm.mono'
  · exact (Complex.continuous_exp.comp (by fun_prop:Continuous (fun t:ℝ=>(u*t:ℝ)*Complex.I))).aestronglyMeasurable.mul
      H.ofReal.aestronglyMeasurable
  · exact ae_of_all _ (fun t=>by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real])

theorem uvFourier_real_eq{f:ℝ→ℝ}(H:IntegrableOn f (Ioi 0))(u:ℝ):
    (uvFourier f u).re=∫t in Ioi (0:ℝ),f t*Real.cos (u*t):=by
  unfold uvFourier
  have R:(∫t in Ioi (0:ℝ),(Complex.exp ((u*t:ℝ)*Complex.I)*(f t:ℂ)).re)=
      (∫t in Ioi (0:ℝ),Complex.exp ((u*t:ℝ)*Complex.I)*(f t:ℂ)).re:=integral_re (uvFourier_L1 H u)
  rw [←R]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change (Complex.exp ((u*t:ℝ)*Complex.I)*(f t:ℂ)).re=f t*Real.cos (u*t)
  rw [Complex.exp_mul_I]
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem uvFourier_imag_eq{f:ℝ→ℝ}(H:IntegrableOn f (Ioi 0))(u:ℝ):
    (uvFourier f u).im=∫t in Ioi (0:ℝ),f t*Real.sin (u*t):=by
  unfold uvFourier
  have R:(∫t in Ioi (0:ℝ),(Complex.exp ((u*t:ℝ)*Complex.I)*(f t:ℂ)).im)=
      (∫t in Ioi (0:ℝ),Complex.exp ((u*t:ℝ)*Complex.I)*(f t:ℂ)).im:=integral_im (uvFourier_L1 H u)
  rw [←R]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change (Complex.exp ((u*t:ℝ)*Complex.I)*(f t:ℂ)).im=f t*Real.sin (u*t)
  rw [Complex.exp_mul_I]
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem uvFourier_atTop_zero(f:ℝ→ℝ):Tendsto (uvFourier f) atTop (𝓝 0):=by
  let F:ℝ→ℂ:=(Ioi (0:ℝ)).indicator (fun t=> (f t:ℂ))
  have H:=Real.zero_at_infty_fourier F
  have L:Tendsto (fun u:ℝ=> -u/(2*Real.pi)) atTop (cocompact ℝ):=by
    have D:=((tendsto_neg_atTop_atBot (G:=ℝ)).atBot_div_const (show 0<2*Real.pi by positivity) :
      Tendsto (fun u:ℝ=> -u/(2*Real.pi)) atTop atBot)
    exact D.mono_right atBot_le_cocompact
  apply (H.comp L).congr
  intro u
  change 𝓕 F (-u/(2*Real.pi))=uvFourier f u
  unfold uvFourier
  rw [Real.fourier_real_eq_integral_exp_smul,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact ae_of_all _ (fun t=>by
    unfold F
    by_cases T:t∈Ioi (0:ℝ)
    · simp only [indicator_of_mem T,smul_eq_mul]
      congr 2
      push_cast
      field_simp [Real.pi_ne_zero] <;>ring
    · simp [indicator_of_notMem T])

theorem true_uv_cos_decay(g:ℝ)(minus:Bool):
    Tendsto (fun u=>∫t in Ioi (0:ℝ),uvRemainder g minus t*Real.cos (u*t)) atTop (𝓝 0):=by
  have H:=(Complex.continuous_re.tendsto 0).comp (uvFourier_atTop_zero (uvRemainder g minus))
  simp only [Complex.zero_re,Function.comp_def] at H
  simpa only [uvFourier_real_eq (uvRemainder_L1 g minus)] using H

theorem true_uv_sin_decay(g:ℝ)(minus:Bool):
    Tendsto (fun u=>∫t in Ioi (0:ℝ),uvRemainder g minus t*Real.sin (u*t)) atTop (𝓝 0):=by
  have H:=(Complex.continuous_im.tendsto 0).comp (uvFourier_atTop_zero (uvRemainder g minus))
  simp only [Complex.zero_im,Function.comp_def] at H
  simpa only [uvFourier_imag_eq (uvRemainder_L1 g minus)] using H

#print axioms true_uv_cos_decay
#print axioms true_uv_sin_decay
end AdS5CFT4.Perturbative.BES.Cusp
