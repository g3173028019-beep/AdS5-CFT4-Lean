import AdS5CFT4.Localization.CuspLadderDarbouxWave
/-! Actual L² preservation of the Darboux first-order operators.
All bounded multiplication and addition estimates refer to measured
squares, rather than a formal norm on a polynomial coefficient vector. -/
noncomputable section
open Real Set MeasureTheory
namespace AdS5CFT4.Localization.LadderSpectrum
open AdS5CFT4.Perturbative.CuspLadder
open AdS5CFT4.Localization.LadderFinite

lemma sq_add_int(f g:ℝ→ℝ)(F:Continuous f)(G:Continuous g)
    (I:Integrable (fun x=>f x^2))(J:Integrable (fun x=>g x^2)):
    Integrable (fun x=>(f x+g x)^2):=by
  apply ((I.add J).const_mul 2).mono' ((F.add G).pow 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖(f x+g x)^2‖ ≤ 2*(f x^2+g x^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f x-g x)]
lemma sq_neg_int(f:ℝ→ℝ)(I:Integrable (fun x=>f x^2)):
    Integrable (fun x=>(-f x)^2):=by simpa only [neg_sq] using I
lemma sq_sub_int(f g:ℝ→ℝ)(F:Continuous f)(G:Continuous g)
    (I:Integrable (fun x=>f x^2))(J:Integrable (fun x=>g x^2)):
    Integrable (fun x=>(f x-g x)^2):=by
  simpa only [Pi.neg_apply,sub_eq_add_neg] using sq_add_int f (-g) F G.neg I (sq_neg_int g J)
lemma sq_scale_int(f:ℝ→ℝ)(I:Integrable (fun x=>f x^2))(c:ℝ):
    Integrable (fun x=>(c*f x)^2):=by
  simpa only [mul_pow] using I.const_mul (c^2)
lemma sq_q_int(v:ℝ)(V:0 ≤ v)(f:ℝ→ℝ)(F:Continuous f)
    (I:Integrable (fun x=>f x^2)):Integrable (fun x=>(q v x*f x)^2):=by
  apply (I.const_mul ((v/2)^2)).mono' (((q_cont v).mul F).pow 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖(q v x*f x)^2‖ ≤ (v/2)^2*f x^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,←sq_abs (q v x)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (q_abs_bound V x) 2) (sq_nonneg _)

theorem continuous_cross_int(f g:ℝ→ℝ)(F:Continuous f)(G:Continuous g)
    (I:Integrable (fun x=>f x^2))(J:Integrable (fun x=>g x^2)):
    Integrable (fun x=>f x*g x):=by
  apply ((I.add J).div_const 2).mono' (F.mul G).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖f x*g x‖ ≤ (f x^2+g x^2)/2
  rw [Real.norm_eq_abs,abs_mul]
  nlinarith [sq_nonneg (|f x|-|g x|),sq_abs (f x),sq_abs (g x)]

#print axioms sq_q_int
#print axioms continuous_cross_int
end AdS5CFT4.Localization.LadderSpectrum
