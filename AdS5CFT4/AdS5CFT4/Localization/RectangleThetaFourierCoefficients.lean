import AdS5CFT4.Localization.RectangleThetaSpectrum
import Mathlib.Analysis.Fourier.AddCircle
/-! The genuine continuous even-periodic theta function on the unit
circle has real complex Fourier coefficients equal to its actual
cosine modes. Every negative mode is the corresponding positive
one, including the origin separately.
-/
noncomputable section
open Real MeasureTheory Complex Filter Function Set
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel

local instance one_period_pos:Fact (0 < (1:ℝ)):=⟨by norm_num⟩

def circleAxion(y:ℝ)(Y:0 < y):C(AddCircle (1:ℝ),ℂ) where
  toFun:=AddCircle.liftIoc (1:ℝ) 0 (fun x↦(axion y Y x:ℂ))
  continuous_toFun:=AddCircle.liftIoc_zero_continuous
    (by rw [←zero_add (1:ℝ),axion_period y Y 0])
    (axion_complex_cont y Y).continuousOn

theorem circle_coe(y x:ℝ)(Y:0 < y):
    circleAxion y Y (x:AddCircle (1:ℝ))=(axion y Y x:ℂ):=by
  change AddCircle.liftIoc (1:ℝ) 0 (fun x↦(axion y Y x:ℂ)) (x:AddCircle (1:ℝ))=_
  have P:Periodic (fun x:ℝ↦(axion y Y x:ℂ)) 1:=fun x↦by
    change (axion y Y (x+1):ℂ)=(axion y Y x:ℂ)
    rw [axion_period y Y x]
  rw [AddCircle.liftIoc_eq_periodicLift P,Function.Periodic.lift_coe]

theorem cos_natAbs(n:ℤ)(x:ℝ):
    Real.cos (2*π*(n:ℝ)*x)=Real.cos (2*π*(n.natAbs:ℝ)*x):=by
  cases n with
  | ofNat k=>simp
  | negSucc k=>
    simp only [Int.natAbs_negSucc,Int.cast_negSucc,Nat.cast_add,Nat.cast_one,Nat.cast_succ]
    rw [show 2*π*(-((k:ℝ)+1))*x= -(2*π*((k:ℝ)+1)*x) by ring,Real.cos_neg]

def complexMode(y:ℝ)(Y:0 < y)(n:ℤ)(x:ℝ):ℂ:=
    Complex.exp (((-(2*π*(n:ℝ)*x):ℝ):ℂ)*I)*(axion y Y x:ℂ)

theorem complexMode_cont(y:ℝ)(Y:0 < y)(n:ℤ):Continuous (complexMode y Y n):=by
  unfold complexMode
  exact (Complex.continuous_exp.comp (by fun_prop)).mul (axion_complex_cont y Y)

theorem mode_re(y x:ℝ)(Y:0 < y)(n:ℤ):
    (complexMode y Y n x).re=osc (n.natAbs:ℝ) x*axion y Y x:=by
  unfold complexMode osc
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.exp_re,Complex.mul_im,Complex.I_im,Complex.I_re,mul_one,zero_add,add_zero,
    zero_mul]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,Real.exp_zero,one_mul,Real.cos_neg]
  exact congrArg (fun t:ℝ↦t*axion y Y x) (cos_natAbs n x)

theorem mode_im(y x:ℝ)(Y:0 < y)(n:ℤ):
    (complexMode y Y n x).im= -(Real.sin (2*π*(n:ℝ)*x)*axion y Y x):=by
  unfold complexMode
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
    Complex.exp_im,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,sub_zero,
    Real.exp_zero,one_mul,mul_one,add_zero,Real.sin_neg,neg_mul]

theorem actual_complex_coeff(y:ℝ)(Y:0 < y)(n:ℤ):
    AddCircle.fourierCoeff (circleAxion y Y) n=(thetaMode n.natAbs y Y:ℂ):=by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  norm_num only [zero_add,div_one,one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have E:(fun x:ℝ↦AddCircle.fourier (-n) (x:AddCircle (1:ℝ)) • circleAxion y Y (x:AddCircle (1:ℝ)))=
    complexMode y Y n:=by
    funext x
    rw [circle_coe,AddCircle.fourier_coe_apply,smul_eq_mul]
    unfold complexMode
    congr 1
    push_cast
    ring
  rw [E]
  have H:Integrable (complexMode y Y n) unit:=
    (complexMode_cont y Y n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply Complex.ext
  · have J:=integral_re H
    simp only [RCLike.re_to_complex] at J
    rw [←J,Complex.ofReal_re]
    simp_rw [mode_re,thetaMode,axion]
  · have J:=integral_im H
    simp only [RCLike.im_to_complex] at J
    rw [←J,Complex.ofReal_im]
    simp_rw [mode_im]
    rw [integral_neg,axion_sine_zero y Y n,neg_zero]

theorem complexCoeff_summable(y:ℝ)(Y:0 < y):
    Summable (AddCircle.fourierCoeff (circleAxion y Y)):=by
  change Summable (fun n:ℤ↦AddCircle.fourierCoeff (circleAxion y Y) n)
  simp_rw [actual_complex_coeff]
  have S:Summable (fun n:ℤ↦thetaMode n.natAbs y Y):=by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · change Summable (fun k:ℕ↦thetaMode (Int.natAbs (k:ℤ)) y Y)
      simp_rw [Int.natAbs_natCast]
      exact thetaMode_summable y Y
    · change Summable (fun k:ℕ↦thetaMode (Int.natAbs (-(k:ℤ))) y Y)
      simp_rw [Int.natAbs_neg,Int.natAbs_natCast]
      exact thetaMode_summable y Y
  exact Complex.ofRealCLM.summable S
#print axioms actual_complex_coeff
#print axioms complexCoeff_summable
end AdS5CFT4.Localization.RectangleBorel
