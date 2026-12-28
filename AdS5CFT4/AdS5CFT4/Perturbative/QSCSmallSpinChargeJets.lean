import AdS5CFT4.Perturbative.QSCPMuPointwise
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! Independent first-spin jet of the literal asymptotic charge
products in 1402.0871v3 Eqs.(2.12),(2.13). The expansion
Delta=J+S+gamma must retain the classical S term. The physical
charge formulas are input; their derivatives and corrected
anomalous-dimension readout below are genuinely verified. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex

def delta(J slope:ℂ)(s:ℂ):ℂ:=J+(1+slope)*(s:ℂ)
def firstProduct(J slope:ℂ)(s:ℂ):ℂ:=(((J+(s:ℂ)-2)^2-delta J slope s^2)*
  ((J-(s:ℂ))^2-delta J slope s^2))/(16*I*J*(J-1))
def secondProduct(J slope:ℂ)(s:ℂ):ℂ:=(((J-(s:ℂ)+2)^2-delta J slope s^2)*
  ((J+(s:ℂ))^2-delta J slope s^2))/(16*I*J*(J+1))

theorem delta_jet(J slope:ℂ)(s:ℂ):HasDerivAt (delta J slope) (1+slope) s:=by
  convert ((hasDerivAt_id' s).const_mul (1+slope)).const_add J using 1
  · rfl
  · simp

theorem firstProduct_jet(J slope:ℂ)(J0:J≠0)(J1:J-1≠0):
    HasDerivAt (firstProduct J slope) ((2+slope)/(2*I)) 0:=by
  have D:=delta_jet J slope 0
  have C:=hasDerivAt_id' (0:ℂ)
  have A:=((((C.const_add J).sub_const 2).pow 2).sub (D.pow 2))
  have B:=(((C.const_sub J).pow 2).sub (D.pow 2))
  have H:HasDerivAt (firstProduct J slope)
    (((2*(J-2)-2*J*(1+slope))*0+
      ((J-2)^2-J^2)*(-2*J-2*J*(1+slope)))/(16*I*J*(J-1))) 0:=by
    convert (A.mul B).div_const (16*I*J*(J-1)) using 1
    · rfl
    · simp only [Pi.sub_apply,Pi.pow_apply,Nat.reduceSubDiff,pow_one,delta,zero_add,sub_zero,mul_zero,add_zero,sub_self,one_mul]
      ring
  convert H using 1
  field_simp [J0,J1,Complex.I_ne_zero]
  ring

theorem secondProduct_jet(J slope:ℂ)(J0:J≠0)(J1:J+1≠0):
    HasDerivAt (secondProduct J slope) (-slope/(2*I)) 0:=by
  have D:=delta_jet J slope 0
  have C:=hasDerivAt_id' (0:ℂ)
  have A:=((((C.const_sub J).add_const 2).pow 2).sub (D.pow 2))
  have B:=(((C.const_add J).pow 2).sub (D.pow 2))
  have H:HasDerivAt (secondProduct J slope)
    (((-2*(J+2)-2*J*(1+slope))*0+
      ((J+2)^2-J^2)*(2*J-2*J*(1+slope)))/(16*I*J*(J+1))) 0:=by
    convert (A.mul B).div_const (16*I*J*(J+1)) using 1
    · rfl
    · simp only [Pi.sub_apply,Pi.pow_apply,Nat.reduceSubDiff,pow_one,delta,zero_add,sub_zero,mul_zero,add_zero,sub_self,one_mul]
      ring
  convert H using 1
  field_simp [J0,J1,Complex.I_ne_zero]
  ring

theorem measured_charge_jets(J slope:ℂ)(J0:J≠0)(J1:J-1≠0)(J2:J+1≠0):
    HasDerivAt (fun s=>I*(firstProduct J slope s+secondProduct J slope s)) 1 0 ∧
    HasDerivAt (fun s=>I*(firstProduct J slope s-secondProduct J slope s)) (1+slope) 0 ∧
    HasDerivAt (fun s=> -2*I*secondProduct J slope s) slope 0:=by
  have A:=firstProduct_jet J slope J0 J1
  have B:=secondProduct_jet J slope J0 J2
  constructor
  · convert (A.add B).const_mul I using 1
    field_simp [Complex.I_ne_zero] <;> ring
  constructor
  · convert (A.sub B).const_mul I using 1
    field_simp [Complex.I_ne_zero] <;> ring
  · convert B.const_mul (-2*I) using 1
    field_simp [Complex.I_ne_zero] <;> ring

#print axioms measured_charge_jets
end AdS5CFT4.Perturbative.QSC.SmallSpin
