import AdS5CFT4.Localization.WallCoulombBarnes
/-! The actual mass-shifted log-beta Fourier densities, with
oppositely shifted imaginary parts of their two exponents.
Real-line frequency translation preserves L1, so no contour
movement across Gamma poles is required. -/
noncomputable section
open Real MeasureTheory FourierTransform
open scoped FourierTransform
namespace AdS5CFT4.Localization.WallCoulomb
open AdS5CFT4.SUSY.BetaContour
open AdS4CFT3.MellinContactDoubleFourier
open AdS5CFT4.SUSY.ComplexBeta

def plus(a m:ℝ):ℂ:=(a:ℂ)+(m:ℂ)*Complex.I
def minus(b m:ℝ):ℂ:=(b:ℂ)-(m:ℂ)*Complex.I

theorem shifted_transform{a b:ℝ}(A:0<a)(B:0<b)(m x:ℝ):
    𝓕 (L (plus a m) (minus b m)) x=𝓕 (profile a b) (x-m/(2*π)):=by
  have AP:0<(plus a m).re:=by simpa [plus,Complex.mul_re] using A
  have BP:0<(minus b m).re:=by simpa [minus,Complex.mul_re] using B
  rw [ft AP BP,transform A B]
  have F:freq (x-m/(2*π))=freq x+(m:ℂ)*Complex.I:=by
    unfold freq
    push_cast
    field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
    <;>ring
  unfold plus minus
  rw [F]
  congr 1 <;>ring

theorem shifted_int{a b:ℝ}(A:0<a)(B:0<b)(m:ℝ):
    Integrable (𝓕 (L (plus a m) (minus b m))):=by
  simp_rw [show 𝓕 (L (plus a m) (minus b m))=
    (fun x=>𝓕 (profile a b) (x-m/(2*π))) from funext (shifted_transform A B m)]
  have H:Integrable (𝓕 (profile a b)):=intFT (A:=(a:ℂ)) (by simpa using A) B
  exact (measurePreserving_add_right volume (-(m/(2*π)))).integrable_comp_of_integrable H

theorem shifted_double{a b:ℝ}(A:0<a)(B:0<b)(m x:ℝ):
    𝓕 (𝓕 (L (plus a m) (minus b m))) x=L (minus b m) (plus a m) x:=by
  have AP:0<(plus a m).re:=by simpa [plus,Complex.mul_re] using A
  have BP:0<(minus b m).re:=by simpa [minus,Complex.mul_re] using B
  have H:=congrFun ((cont (plus a m) (minus b m)).fourierInv_fourier_eq
      (intL AP BP) (shifted_int A B m)) (-x)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,reflect] at H
  exact H

theorem shifted_glue{a b:ℝ}(A:0<a)(B:0<b)(m:ℝ):
    (∫x:ℝ,(Complex.Gamma (plus a m+freq x)*Complex.Gamma (minus b m-freq x))*
      (Complex.Gamma (plus a (-m)+freq x)*Complex.Gamma (minus b (-m)-freq x)))=
      ((Real.Gamma (a+b):ℝ):ℂ)^2*
      (∫t,L (plus a (-m)) (minus b (-m)) t*L (minus b m) (plus a m) t):=by
  have AP(y:ℝ):0<(plus a y).re:=by simpa [plus,Complex.mul_re] using A
  have BP(y:ℝ):0<(minus b y).re:=by simpa [minus,Complex.mul_re] using B
  have H:=translated (𝓕 (L (plus a m) (minus b m))) (L (plus a (-m)) (minus b (-m)))
    (cft (AP m) (BP m)) (cont _ _) (shifted_int A B m) (intL (AP (-m)) (BP (-m))) 0
  simp only [add_zero,phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at H
  simp_rw [shifted_double A B m] at H
  have E(y x:ℝ):Complex.Gamma (plus a y+freq x)*Complex.Gamma (minus b y-freq x)=
      (Real.Gamma (a+b):ℂ)*𝓕 (L (plus a y) (minus b y)) x:=by
    rw [ft (AP y) (BP y),ratio,show plus a y+freq x+(minus b y-freq x)=((a+b:ℝ):ℂ) by unfold plus minus;push_cast;ring,
      Complex.Gamma_ofReal]
    field_simp [show ((Real.Gamma (a+b):ℝ):ℂ)≠0 from Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (add_pos A B)).ne']
  rw [←H,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [E m x,E (-m) x]
  ring

#print axioms shifted_int
#print axioms shifted_glue
end AdS5CFT4.Localization.WallCoulomb
