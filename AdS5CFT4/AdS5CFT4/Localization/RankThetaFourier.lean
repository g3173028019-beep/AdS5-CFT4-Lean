import AdS5CFT4.Localization.RankThetaAxion
import AdS5CFT4.Localization.RectangleThetaFourierCoefficients
import AdS5CFT4.Localization.RankThetaZeroExact
/-! # True entire Fourier spectrum and reconstruction of the original arbitrary-rank modular candidate
The physical zero sector is the originally measured partition response.
The actual positive coefficients are the finite ordered-divisor Schwinger
integrals, their negative counterparts follow evenness, and the entire
series is absolutely summable by the independently verified kernel norm.
This is an equality of the modular candidate with its Fourier expansion,
not an assumption about arbitrary-rank Nekrasov instanton residues.
-/
noncomputable section
open Real MeasureTheory Complex Filter Function Set
open scoped Topology
namespace AdS5CFT4.Localization.RankTheta
local instance one_period_pos:Fact (0<(1:ℝ)):=⟨by norm_num⟩

def circleAxion(n:ℕ)(N:2≤n)(y:ℝ)(Y:0<y):C(AddCircle (1:ℝ),ℂ) where
  toFun:=AddCircle.liftIoc (1:ℝ) 0 (fun x↦(axion n y Y x:ℂ))
  continuous_toFun:=AddCircle.liftIoc_zero_continuous
    (by rw [←zero_add (1:ℝ),axion_period N y Y 0])
    (axion_complex_cont N y Y).continuousOn

theorem circle_coe(n:ℕ)(N:2≤n)(y x:ℝ)(Y:0<y):
    circleAxion n N y Y (x:AddCircle (1:ℝ))=(axion n y Y x:ℂ):=by
  change AddCircle.liftIoc (1:ℝ) 0 (fun x↦(axion n y Y x:ℂ)) (x:AddCircle (1:ℝ))=_
  have P:Periodic (fun x:ℝ↦(axion n y Y x:ℂ)) 1:=fun x↦by
    change (axion n y Y (x+1):ℂ)=(axion n y Y x:ℂ)
    rw [axion_period N y Y x]
  rw [AddCircle.liftIoc_eq_periodicLift P,Function.Periodic.lift_coe]

def complexMode(n:ℕ)(y:ℝ)(Y:0<y)(k:ℤ)(x:ℝ):ℂ:=
    Complex.exp (((-(2*π*(k:ℝ)*x):ℝ):ℂ)*I)*(axion n y Y x:ℂ)
theorem complexMode_cont{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y)(k:ℤ):Continuous (complexMode n y Y k):=by
  unfold complexMode
  exact (Complex.continuous_exp.comp (by fun_prop)).mul (axion_complex_cont N y Y)

theorem mode_re(n:ℕ)(y x:ℝ)(Y:0<y)(k:ℤ):
    (complexMode n y Y k x).re=osc (k.natAbs:ℝ) x*axion n y Y x:=by
  unfold complexMode osc RectangleBorel.osc
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.exp_re,Complex.mul_im,Complex.I_im,Complex.I_re,mul_one,zero_add,add_zero,zero_mul]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,Real.exp_zero,one_mul,Real.cos_neg]
  exact congrArg (fun t:ℝ↦t*axion n y Y x) (RectangleBorel.cos_natAbs k x)

theorem mode_im(n:ℕ)(y x:ℝ)(Y:0<y)(k:ℤ):
    (complexMode n y Y k x).im= -(Real.sin (2*π*(k:ℝ)*x)*axion n y Y x):=by
  unfold complexMode
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
    Complex.exp_im,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,sub_zero,
    Real.exp_zero,one_mul,mul_one,add_zero,Real.sin_neg,neg_mul]

theorem actual_complex_coeff(n:ℕ)(N:2≤n)(y:ℝ)(Y:0<y)(k:ℤ):
    AddCircle.fourierCoeff (circleAxion n N y Y) k=(mode n k.natAbs y Y:ℂ):=by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  norm_num only [zero_add,div_one,one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have E:(fun x:ℝ↦AddCircle.fourier (-k) (x:AddCircle (1:ℝ)) • circleAxion n N y Y (x:AddCircle (1:ℝ)))=
    complexMode n y Y k:=by
    funext x
    rw [circle_coe,AddCircle.fourier_coe_apply,smul_eq_mul]
    unfold complexMode
    congr 1
    push_cast
    ring
  rw [E]
  have H:Integrable (complexMode n y Y k) unit:=(complexMode_cont N y Y k).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply Complex.ext
  · have J:=integral_re H
    simp only [RCLike.re_to_complex] at J
    rw [←J,Complex.ofReal_re]
    simp_rw [mode_re,mode,axion]
    rw [intervalIntegral.integral_of_le zero_le_one]
  · have J:=integral_im H
    simp only [RCLike.im_to_complex] at J
    rw [←J,Complex.ofReal_im]
    simp_rw [mode_im]
    rw [integral_neg,axion_sine_zero N y Y k,neg_zero]

theorem complexCoeff_summable(n:ℕ)(N:2≤n)(y:ℝ)(Y:0<y):
    Summable (AddCircle.fourierCoeff (circleAxion n N y Y)):=by
  change Summable (fun k:ℤ↦AddCircle.fourierCoeff (circleAxion n N y Y) k)
  simp_rw [actual_complex_coeff]
  have S:Summable (fun k:ℤ↦mode n k.natAbs y Y):=by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · change Summable (fun k:ℕ↦mode n (Int.natAbs (k:ℤ)) y Y)
      simp_rw [Int.natAbs_natCast]
      exact spectrum_summable N Y
    · change Summable (fun k:ℕ↦mode n (Int.natAbs (-(k:ℤ))) y Y)
      simp_rw [Int.natAbs_neg,Int.natAbs_natCast]
      exact spectrum_summable N Y
  exact Complex.ofRealCLM.summable S

def realSpec(n:ℕ)(y:ℝ)(Y:0<y)(x:ℝ)(k:ℤ):ℝ:=
    mode n k.natAbs y Y*Real.cos (2*π*(k:ℝ)*x)

theorem realSpec_even(n:ℕ)(y:ℝ)(Y:0<y)(x:ℝ)(k:ℤ):
    realSpec n y Y x (-k)=realSpec n y Y x k:=by
  unfold realSpec
  rw [Int.natAbs_neg,Int.cast_neg,show 2*π*(-(k:ℝ))*x= -(2*π*(k:ℝ)*x) by ring,Real.cos_neg]

theorem real_series(n:ℕ)(N:2≤n)(y:ℝ)(Y:0<y)(x:ℝ):
    HasSum (realSpec n y Y x) (axion n y Y x):=by
  have H:=AddCircle.hasSum_fourier_series_apply_of_summable
    (complexCoeff_summable n N y Y) (x:AddCircle (1:ℝ))
  have R:=Complex.reCLM.hasSum H
  convert R using 1
  · funext k
    change realSpec n y Y x k=
      (AddCircle.fourierCoeff (circleAxion n N y Y) k • AddCircle.fourier k (x:AddCircle (1:ℝ))).re
    rw [actual_complex_coeff,AddCircle.fourier_coe_apply,smul_eq_mul]
    unfold realSpec
    simp only [Complex.ofReal_one,div_one]
    have E:(2*↑π*I*(k:ℂ)*↑x)=(((2*π*(k:ℝ)*x):ℝ):ℂ)*I:=by push_cast;ring
    rw [E]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_re,Complex.I_re,Complex.I_im,mul_zero,Real.exp_zero,one_mul,
      Complex.mul_im,zero_add,mul_one,add_zero]
  · change axion n y Y x=(circleAxion n N y Y (x:AddCircle (1:ℝ))).re
    rw [circle_coe,Complex.ofReal_re]

theorem mode_zero_measured(n:ℕ)(y:ℝ)(Y:0<y):
    mode (n+2) 0 y Y=JointHermite.measuredJ n (1/(2*Real.sqrt (π*y))):=by
  unfold mode osc RectangleBorel.osc
  simp only [Nat.cast_zero,mul_zero,zero_mul,Real.cos_zero,one_mul]
  exact complete_zero_Fourier n Y

theorem complete_lattice_series(n:ℕ)(y:ℝ)(Y:0<y)(x:ℝ):
    axion (n+2) y Y x=JointHermite.measuredJ n (1/(2*Real.sqrt (π*y)))+
      2*∑'k:ℕ+,(∑p∈RectangleBorel.positiveFactors (k:ℕ) k.pos,
        Real.sqrt y*schwinger (n+2) (p:ℕ) ((k:ℕ)/(p:ℕ):ℕ) (π*y))*Real.cos (2*π*(k:ℕ)*x):=by
  have S:=real_series (n+2) (by omega) y Y x
  rw [←S.tsum_eq,tsum_int_eq_zero_add_two_mul_tsum_pnat (realSpec_even (n+2) y Y x) S.summable]
  unfold realSpec
  simp only [Int.natAbs_zero,Int.cast_zero,mul_zero,zero_mul,Real.cos_zero,mul_one,nsmul_eq_mul,Nat.cast_ofNat]
  rw [mode_zero_measured n y Y]
  congr 2
  apply tsum_congr
  intro k
  rw [show Int.natAbs ((k:ℕ):ℤ)=(k:ℕ) from Int.natAbs_natCast (k:ℕ),finite_charged (by omega) k.pos y Y]
  push_cast
  rfl

#print axioms actual_complex_coeff
#print axioms complete_lattice_series
end AdS5CFT4.Localization.RankTheta
