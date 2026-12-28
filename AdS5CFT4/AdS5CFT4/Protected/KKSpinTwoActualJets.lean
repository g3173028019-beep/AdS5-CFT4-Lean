import AdS5CFT4.Protected.KKSpinTwoMode
/-! Exact parameter jets of the actual reciprocal metric coefficients.
They preserve the product volume and give the linear shear and the
quadratic diagonal correction before any field equation is used. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Shear
open Real
def plusMetric(z H ε:ℝ):ℝ:=z⁻¹^2*exp (ε*H)
def minusMetric(z H ε:ℝ):ℝ:=z⁻¹^2*exp (-ε*H)
lemma plus_deriv(z H ε:ℝ):HasDerivAt (plusMetric z H) (plusMetric z H ε*H) ε:=by
 convert (((hasDerivAt_id' ε).mul_const H).exp).const_mul (z⁻¹^2) using 1
 · rfl
 · simp [plusMetric] <;>ring
lemma minus_deriv(z H ε:ℝ):HasDerivAt (minusMetric z H) (-minusMetric z H ε*H) ε:=by
 convert ((((hasDerivAt_id' ε).neg).mul_const H).exp).const_mul (z⁻¹^2) using 1
 · ext t;unfold minusMetric;simp <;>ring
 · simp [minusMetric] <;>ring
theorem actual_first(z H:ℝ):
 deriv (plusMetric z H) 0=z⁻¹^2*H ∧ deriv (minusMetric z H) 0= -(z⁻¹^2*H):=by
 rw [(plus_deriv z H 0).deriv,(minus_deriv z H 0).deriv]
 simp [plusMetric,minusMetric]
theorem second_truth(z H:ℝ):
 deriv (deriv (plusMetric z H)) 0=z⁻¹^2*H^2 ∧
 deriv (deriv (minusMetric z H)) 0=z⁻¹^2*H^2:=by
 have p:deriv (plusMetric z H)=fun t=>plusMetric z H t*H:=funext fun t=>(plus_deriv z H t).deriv
 have m:deriv (minusMetric z H)=fun t=>-minusMetric z H t*H:=funext fun t=>(minus_deriv z H t).deriv
 have q:HasDerivAt (fun t=>-minusMetric z H t*H) (minusMetric z H 0*H*H) 0:=by
  convert (((minus_deriv z H 0).neg).mul_const H) using 1 <;>ring
 rw [p,m,((plus_deriv z H 0).mul_const H).deriv,q.deriv]
 constructor<;>simp [plusMetric,minusMetric]<;>ring
theorem actual_volume(z H ε:ℝ):plusMetric z H ε*minusMetric z H ε=z⁻¹^4:=by
 unfold plusMetric minusMetric
 calc _=z⁻¹^4*(exp (ε*H)*exp (-ε*H)):=by ring
      _=_:=by rw [←exp_add,show ε*H+(-ε)*H=0 by ring,exp_zero,mul_one]
end AdS5CFT4.Protected.KK.Shear
#print axioms AdS5CFT4.Protected.KK.Shear.second_truth
