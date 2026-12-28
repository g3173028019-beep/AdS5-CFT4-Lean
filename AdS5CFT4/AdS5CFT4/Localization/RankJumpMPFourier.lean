import AdS5CFT4.Localization.RankJumpShiftedGamma
import AdS5CFT4.Localization.RankJumpUndampedMoments
import AdS5CFT4.SUSY.ComplexBetaGlue
/-! Actual finite-rank rank-jump single-eigenvalue characteristic
transform. The real Gamma weight is the original zero-regulator
shifted measure, not a model probability inserted in its place.
Euler beta transform and genuine L¹ Fourier inversion are reused. -/
noncomputable section
open MeasureTheory Real FourierTransform
open scoped FourierTransform
namespace AdS5CFT4.Localization.RankJumpMP
open RankJumpShifted
open AdS5CFT4.SUSY.BetaContour
open AdS5CFT4.SUSY.ComplexBeta
open AdS4CFT3.MellinContactDoubleFourier

def exponent(odd:Bool)(m:ℕ):ℕ:=2*m+(if odd then 2 else 1)
def h(odd:Bool)(m:ℕ):ℝ:=(exponent odd m:ℝ)/2

lemma h_pos(odd:Bool)(m:ℕ):0<h odd m:=by
  cases odd <;>unfold h exponent <;>simp <;> positivity

lemma actualGamma(odd:Bool)(m:ℕ)(x:ℝ):
    gammaPair (h odd m) x=2*(π:ℂ)*(oneWeight odd m x:ℂ):=by
  cases odd
  · have E:h false m=(m:ℝ)+1/2:=by unfold h exponent;simp;ring
    rw [E,gamma_even];rfl
  · have E:h true m=(m:ℝ)+1:=by unfold h exponent;simp;ring
    rw [E,gamma_odd];rfl

def wave(s x:ℝ):ℂ:=Complex.exp ((s*x:ℝ)*Complex.I)
def transform(odd:Bool)(m:ℕ)(s:ℝ):ℂ:=∫x:ℝ,(oneWeight odd m x:ℂ)*wave s x

theorem profile_actual(d:ℕ)(s:ℝ):
    profile ((d:ℝ)/2) ((d:ℝ)/2) s=((1/(2*cosh (s/2)))^d:ℝ):=by
  have P:=sigmoid_pos s
  have Q:0<1-sigmoid s:=sub_pos.mpr (sigmoid_lt_one s)
  have H:sigmoid s*(1-sigmoid s)=(1/(2*cosh (s/2)))^2:=by
    rw [sigmoid_def]
    have E:exp s=exp (s/2)^2:=by rw [sq,←exp_add];congr 1;ring
    rw [cosh_eq,exp_neg,exp_neg,E]
    field_simp [exp_ne_zero]
    ring
  have R:0<1/(2*cosh (s/2)):=by positivity
  unfold profile L X Y
  rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_exp]
  congr 1
  rw [show log (sigmoid s)*((d:ℝ)/2)+log (1-sigmoid s)*((d:ℝ)/2)=
    (log (sigmoid s)+log (1-sigmoid s))*((d:ℝ)/2) by ring,
    ←Real.log_mul P.ne' Q.ne',H,Real.log_pow]
  change Real.exp ((↑(2:ℕ)*log (1/(2*cosh (s/2))))*((d:ℝ)/2))=_
  rw [show (↑(2:ℕ)*log (1/(2*cosh (s/2))))*((d:ℝ)/2)=(d:ℝ)*log (1/(2*cosh (s/2))) by push_cast;ring,
    Real.exp_natCast_mul,Real.exp_log R]

theorem FourierGamma(odd:Bool)(m:ℕ)(s:ℝ):
    transform odd m s=(Real.Gamma (2*h odd m):ℂ)*profile (h odd m) (h odd m) s:=by
  let a:=h odd m
  have A:0<a:=h_pos odd m
  have E:=AdS5CFT4.SUSY.ComplexBeta.double (A:=(a:ℂ)) (B:=a) (by simpa using A) A s
  rw [formula] at E
  change (∫x:ℝ,phase x s*𝓕 (profile a a) x)=profile a a s at E
  have F(x:ℝ):phase x s*𝓕 (profile a a) x=
      (2*(π:ℂ)/(Real.Gamma (2*a):ℂ))*
        ((oneWeight odd m (-2*π*x):ℂ)*wave s (-2*π*x)):=by
    rw [AdS5CFT4.SUSY.BetaContour.transform A A,ratio,freq]
    have G:((a:ℂ)+((-2*π*x:ℝ):ℂ)*Complex.I)+
        ((a:ℂ)-((-2*π*x:ℝ):ℂ)*Complex.I)=((2*a:ℝ):ℂ):=by push_cast;ring
    rw [G,Complex.Gamma_ofReal]
    change phase x s*(gammaPair a (-2*π*x)/(Real.Gamma (2*a):ℂ))=_
    rw [show a=h odd m by rfl,actualGamma]
    unfold phase wave
    have J: (-2*π*x*s:ℝ)=s*(-2*π*x):=by ring
    rw [J]
    ring
  simp_rw [F] at E
  rw [integral_const_mul] at E
  change (2*(π:ℂ)/(Real.Gamma (2*a):ℂ)) *
    (∫x:ℝ,(fun z:ℝ=>(oneWeight odd m z:ℂ)*wave s z) ((-2*π)*x))=profile a a s at E
  rw [Measure.integral_comp_mul_left (fun z:ℝ=>(oneWeight odd m z:ℂ)*wave s z) (-2*π),abs_inv,abs_of_neg (show -(2:ℝ)*π<0 by linarith [pi_pos]),neg_mul,neg_neg,
    Complex.real_smul] at E
  change (2*(π:ℂ)/(Real.Gamma (2*a):ℂ)) *
    ((((2*π:ℝ)⁻¹:ℝ):ℂ)*transform odd m s)=profile a a s at E
  have G:(Real.Gamma (2*a):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  have P:(π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr pi_ne_zero
  change transform odd m s=(Real.Gamma (2*a):ℂ)*profile a a s
  push_cast at E ⊢
  field_simp [G,P] at E ⊢
  linear_combination E

def mass(odd:Bool)(m:ℕ):ℝ:=Real.Gamma (exponent odd m)/(2:ℝ)^(exponent odd m)

theorem original_characteristic(odd:Bool)(m:ℕ)(s:ℝ):
    transform odd m s=((mass odd m/(cosh (s/2))^(exponent odd m):ℝ):ℂ):=by
  rw [FourierGamma,show 2*h odd m=(exponent odd m:ℝ) by unfold h;ring,h,profile_actual]
  push_cast
  unfold mass
  push_cast
  have C:cosh (s/2)≠0:=(cosh_pos _).ne'
  rw [div_pow,mul_pow]
  ring

#print axioms FourierGamma
#print axioms original_characteristic
end AdS5CFT4.Localization.RankJumpMP
