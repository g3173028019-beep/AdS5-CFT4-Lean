import AdS5CFT4.SUSY.BetaContourDecay

/-! # The absolute six-Gamma integrated AdS₅ Mellin contour
The factor with the sum frequency has the *opposite* imaginary part:
p+q+r=2. A three-profile Fourier convolution from 4/3, independent
of spacetime dimension, collapses it to one genuine Euler beta integral. -/
open MeasureTheory Real FourierTransform
open scoped FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.BetaContour
open AdS4CFT3.MellinContactDoubleFourier

def pair (a b x:ℝ):=Complex.Gamma ((a:ℂ)+freq x)*Complex.Gamma ((b:ℂ)-freq x)
def six (a b c d e f:ℝ):=∫y:ℝ,pair c d y*(∫x:ℝ,pair a b x*pair e f (-(x+y)))

theorem pair_ft {a b:ℝ}(ha:0<a)(hb:0<b)(x:ℝ):pair a b x=(Gamma (a+b):ℂ)*𝓕 (profile a b) x := by
  rw [transform ha hb,ratio,show (a:ℂ)+freq x+(b-freq x)=((a+b:ℝ):ℂ) by push_cast;ring,Complex.Gamma_ofReal]
  unfold pair;field_simp [Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos (add_pos ha hb)).ne']

theorem pair_rev (a b x:ℝ):pair a b (-x)=pair b a x:=by
  unfold pair;rw [show freq (-x)= -freq x by unfold freq;push_cast;ring];simp [sub_eq_add_neg,mul_comm]

theorem ft_cont {a b:ℝ}(ha:0<a)(hb:0<b):Continuous (𝓕 (profile a b)):=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ (ip ha hb)

theorem collapse_six {a b c d e f:ℝ}
    (ha:0<a)(hb:0<b)(hc:0<c)(hd:0<d)(he:0<e)(hf:0<f):
    six a b c d e f =
      ((Gamma (a+b)*Gamma (c+d)*Gamma (e+f)*
        (Gamma (b+d+f)*Gamma (a+c+e)/Gamma ((b+d+f)+(a+c+e))) :ℝ):ℂ) := by
  let P:=fun x↦profile f e x*𝓕 (𝓕 (profile a b)) x
  have C:P=profile (f+b) (e+a):=by funext x;unfold P;rw [double ha hb,combine]
  have T:=collapse (𝓕 (profile a b)) (𝓕 (profile c d)) (profile f e)
    (ft_cont ha hb) (ft_cont hc hd) (cp f e)
    (int_transform ha hb) (int_transform hc hd) (ip hf he)
    (show Continuous P from C ▸ cp _ _) (show Integrable P from C ▸ ip (add_pos hf hb) (add_pos he ha))
  have A:triangle (𝓕 (profile a b)) (𝓕 (profile c d)) (profile f e)=
      ((Gamma (b+d+f)*Gamma (a+c+e)/Gamma ((b+d+f)+(a+c+e)):ℝ):ℂ) := by
    rw [T]
    change (∫x,P x*𝓕 (𝓕 (profile c d)) x)=_
    rw [C];simp_rw [double hc hd,combine]
    rw [show f+b+d=b+d+f by ring,show e+a+c=a+c+e by ring,integral_profile (by positivity) (by positivity)]
  push_cast at A ⊢
  rw [←A];unfold six triangle
  simp_rw [pair_rev _ _ (_+_),pair_ft ha hb,pair_ft hc hd,pair_ft hf he]
  have I (y:ℝ):(∫x,(Gamma (a+b):ℂ)*𝓕 (profile a b) x*((Gamma (f+e):ℂ)*𝓕 (profile f e) (x+y)))=
      (Gamma (a+b):ℂ)*(Gamma (f+e):ℂ)*∫x,𝓕 (profile a b) x*𝓕 (profile f e) (x+y):=by
    rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with x;ring
  simp_rw [I];rw [←integral_const_mul]
  apply integral_congr_ae;filter_upwards with y
  rw [add_comm f e];ring

#print axioms collapse_six
end AdS5CFT4.SUSY.BetaContour
