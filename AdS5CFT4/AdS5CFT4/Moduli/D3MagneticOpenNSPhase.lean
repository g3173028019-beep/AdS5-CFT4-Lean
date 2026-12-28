import AdS5CFT4.Moduli.D3MagneticOpenSpectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Chiral reflection matrix of the actual bosonic magnetic
boundary. The supersymmetric open-string gluing uses this same
rotation in the selected complex plane. The relative minus sign
of the NS spin structure is physical input; its half-shifted
mode constraint is then solved exactly. -/
noncomputable section
namespace AdS5CFT4.Moduli.OpenMagnetic
open Real Complex

def reflection(b:ℝ):ℂ:=(1+I*(b:ℂ))/(1-I*(b:ℂ))

theorem reflection_den_ne(b:ℝ):1-I*(b:ℂ)≠0:=by
  intro H
  have E:=congrArg Complex.re H
  simp [Complex.mul_re] at E

theorem chiral_reflection (b:ℝ)(zτ zσ:ℂ)(B:zσ=I*(b:ℂ)*zτ):
    zτ+zσ=reflection b*(zτ-zσ):=by
  unfold reflection
  rw [B]
  field_simp [reflection_den_ne b] <;>ring

theorem reflection_angle(b:ℝ):reflection b=Complex.exp (2*(magneticAngle b:ℂ)*I):=by
  unfold reflection magneticAngle
  rw [show 2*(arctan b:ℂ)*I=((arctan b:ℂ)*I)+((arctan b:ℂ)*I) by ring,
    Complex.exp_add,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,cos_arctan,sin_arctan]
  push_cast
  have P:((sqrt (1+b^2):ℝ):ℂ)≠0:=by exact_mod_cast (sqrt_pos.mpr (by positivity:0<1+b^2)).ne'
  have S:(((sqrt (1+b^2):ℝ):ℂ))^2=1+(b:ℂ)^2:=by
    norm_cast
    exact sq_sqrt (by positivity)
  field_simp [reflection_den_ne b,P]
  rw [S]
  ring_nf
  rw [Complex.I_sq,show I^3= -I by rw [pow_succ,Complex.I_sq];ring]
  ring

def phase(ω:ℝ):ℂ:=Complex.exp (2*π*(ω:ℂ)*I)

theorem phase_equal(a b:ℝ):phase a=phase b ↔ ∃n:ℤ,a=b+n:=by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,H⟩
    have E:=congrArg Complex.im H
    simp [Complex.mul_im,Complex.mul_re] at E
    refine ⟨n,?_⟩
    apply mul_left_cancel₀ pi_ne_zero
    linarith [E]
  · rintro ⟨n,rfl⟩
    exact ⟨n,by push_cast;ring⟩

theorem phase_half_shift(a:ℝ):phase (a+1/2)= -phase a:=by
  unfold phase
  push_cast
  rw [show 2*(π:ℂ)*((a:ℂ)+1/2)*I=2*π*(a:ℂ)*I+π*I by ring,
    Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

theorem reflected_relative(b0 b1:ℝ):
    reflection b0/reflection b1=phase (relativeAngle b0 b1/π):=by
  rw [reflection_angle,reflection_angle,←Complex.exp_sub]
  unfold phase
  congr 1
  unfold relativeAngle
  push_cast
  field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero] <;>ring

/-- Physical NS monodromy is the negative of the relative endpoint
rotation, whereas Ramond has a plus sign. The frequencies below are
the exact solutions of that input phase relation. -/
theorem actual_NS_fractional(b0 b1 ω:ℝ):
    phase ω= -(reflection b0/reflection b1) ↔
      ∃n:ℤ,ω=(n:ℝ)+1/2+relativeAngle b0 b1/π:=by
  rw [reflected_relative,←phase_half_shift,phase_equal]
  constructor
  · rintro ⟨n,H⟩;exact ⟨n,by linarith⟩
  · rintro ⟨n,H⟩;exact ⟨n,by linarith⟩

#print axioms chiral_reflection
#print axioms reflection_angle
#print axioms actual_NS_fractional
end AdS5CFT4.Moduli.OpenMagnetic
