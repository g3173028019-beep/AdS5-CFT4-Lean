import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Asymptotic charge constraint from the indicated coth moments and phase, including the resonant case. Global gluing is a separate question. See arXiv:1504.06640v3. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Matrix
set_option backward.isDefEq.respectTransparency false

abbrev Vec4:=Fin 4→ℂ
abbrev Mat4:=Matrix (Fin 4) (Fin 4) ℂ
def phase(h:ℂ):ℂ:=Complex.exp (-2*I*(π:ℂ)*h)

def phaseCondition(h:Vec4)(J Z:Mat4):Prop:=
  ∀i j:Fin 4,Z i j+J i j=(Z i j-J i j)*phase (h j)

theorem phase_resonance(h M z:ℂ)(H:z+M=(z-M)*phase h)(E:phase h=1):M=0:=by
  rw [E,mul_one] at H
  linear_combination H/2

theorem phase_difference_integer(h k:ℂ)(H:phase h=phase k):
    ∃n:ℤ,h-k=(n:ℂ):=by
  unfold phase at H
  obtain ⟨n,E⟩:=Complex.exp_eq_exp_iff_exists_int.mp H
  refine ⟨-n,?_⟩
  have N:(-2*I*(π:ℂ))≠0:=mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  apply mul_left_cancel₀ N
  push_cast
  linear_combination E

theorem phase_quantization(h:Vec4)(J Z:Mat4)(H:phaseCondition h J Z)
    (S:Jᵀ= -J)(T:Zᵀ= -Z)(i j:Fin 4)(N:J i j≠0):
    ∃n:ℤ,h i-h j=(n:ℂ):=by
  have A:=H i j
  have B:=H j i
  have J':J j i= -J i j:=congrArg (fun W:Mat4=>W i j) S
  have Z':Z j i= -Z i j:=congrArg (fun W:Mat4=>W i j) T
  rw [J',Z'] at B
  have E:Z i j+J i j=(Z i j-J i j)*phase (h i):=by linear_combination -B
  have D:Z i j-J i j≠0:=by
    intro C
    rw [C,zero_mul] at A
    apply N
    linear_combination A/2-C/2
  apply phase_difference_integer
  exact mul_left_cancel₀ D (E.symm.trans A)

theorem zeroMode_rational(h M z:ℂ)(H:z+M=(z-M)*phase h)(E:phase h≠1):
    z= -M*(1+phase h)/(1-phase h):=by
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm E))).2
  linear_combination H

theorem phase_cos_sin(h:ℂ)(E:phase h≠1):
    (1-phase h)*(I*Complex.cot ((π:ℂ)*h))= -(1+phase h):=by
  let θ:ℂ:=(π:ℂ)*h
  let a:=Complex.exp (θ*I)
  let b:=Complex.exp (-θ*I)
  have J:a*b=1:=by
    unfold a b
    rw [←Complex.exp_add,show θ*I+ -θ*I=0 by ring,Complex.exp_zero]
  have P:phase h=b^2:=by
    unfold phase b θ
    rw [pow_two,←Complex.exp_add]
    congr 1
    ring
  have N:b-a≠0:=by
    intro Q
    have K:b=a:=sub_eq_zero.mp Q
    apply E
    rw [P,pow_two,K]
    -- Replace only one factor by the original b.
    rw [K] at J
    exact J
  unfold Complex.cot Complex.cos Complex.sin
  change (1-phase h)*(I*((a+b)/2/((b-a)*I/2)))= -(1+phase h)
  rw [P]
  field_simp [N,I_ne_zero]
  linear_combination -2*b*J

theorem actual_zeroMode(h M z:ℂ)(H:z+M=(z-M)*phase h)(E:phase h≠1):
    z=I*M*Complex.cot ((π:ℂ)*h):=by
  rw [zeroMode_rational h M z H E]
  apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm E))).2
  have J:=phase_cos_sin h E
  linear_combination -M*J

theorem zeroMode_sign_distinction(h M z:ℂ)(H:z+M=(z-M)*phase h)(E:phase h≠1)
    (M0:M≠0)(C:Complex.cot ((π:ℂ)*h)≠0):
    z≠ -I*M*Complex.cot ((π:ℂ)*h):=by
  rw [actual_zeroMode h M z H E]
  intro P
  have N:I*M*Complex.cot ((π:ℂ)*h)≠0:=mul_ne_zero (mul_ne_zero I_ne_zero M0) C
  apply N
  linear_combination P/2

def hatCharges(d s1 s2:ℂ):Vec4:=
  ![(d-s1-s2+2)/2,(d+s1+s2)/2,(-d-s1+s2+2)/2,(-d+s1-s2)/2]

theorem spin_half_integer(d s1 s2:ℂ)(J Z:Mat4)(H:phaseCondition (hatCharges d s1 s2) J Z)
    (S:Jᵀ= -J)(T:Zᵀ= -Z)(A:J 0 1≠0)(B:J 2 3≠0):
    ∃m n:ℤ,2*s1=(m:ℂ) ∧ 2*s2=(n:ℂ):=by
  obtain ⟨a,E⟩:=phase_quantization _ J Z H S T 0 1 A
  obtain ⟨b,F⟩:=phase_quantization _ J Z H S T 2 3 B
  change (d-s1-s2+2)/2-(d+s1+s2)/2=(a:ℂ) at E
  change (-d-s1+s2+2)/2-(-d+s1-s2)/2=(b:ℂ) at F
  refine ⟨2-a-b,a*(-1)+b,?_⟩
  push_cast
  constructor
  · linear_combination -E-F
  · linear_combination -E+F

theorem spin_sl2_integer(d s:ℂ)(J Z:Mat4)(H:phaseCondition (hatCharges d s 0) J Z)
    (S:Jᵀ= -J)(T:Zᵀ= -Z)(A:J 0 1≠0):
    ∃n:ℤ,s=(n:ℂ):=by
  obtain ⟨a,E⟩:=phase_quantization _ J Z H S T 0 1 A
  change (d-s-0+2)/2-(d+s+0)/2=(a:ℂ) at E
  refine ⟨1-a,?_⟩
  push_cast
  linear_combination -E

#print axioms phase_quantization
#print axioms actual_zeroMode
#print axioms zeroMode_sign_distinction
#print axioms spin_half_integer
#print axioms spin_sl2_integer
end AdS5CFT4.Perturbative.QSC.Omega
