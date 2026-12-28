import AdS5CFT4.SUSY.NSBoundaryFields
import AdS5CFT4.SUSY.NSBoundaryGaugino
/-! True reflected polynomial gaugino coefficients, independently
for each finite-colour/Grassmann coefficient. The normal first
derivative has the complementary Clifford sign. Consequently
the original SUSY variation preserves both Dirichlet values
and the normal-Neumann jets, not merely the value projector. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.IIBSpin.NSBoundary
open ClassicalSYM AdS5CFT4.Gauge
def spinEval(x:Space→ℂ)(ψ:S32→P4):V32:=fun s=>MvPolynomial.eval x (ψ s)
def spinD(μ:Space)(ψ:S32→P4):S32→P4:=fun s=>pderiv μ (ψ s)
def reflectedSpin(ψ:S32→P4):Prop:=
 ∀s,reflectPoly (ψ s)=∑t:S32,C (gate s t)*ψ t
theorem actual_spin_boundary(x:Space→ℂ)(hx:x 3=0)(ψ:S32→P4)(h:reflectedSpin ψ):
 gateFix (spinEval x ψ):=by
 change gate*ᵥspinEval x ψ=_
 funext s
 have H:=congrArg (MvPolynomial.eval x) (h s)
 rw [true_fixed_evaluation x hx] at H
 simpa [spinEval,Matrix.mulVec,dotProduct,map_sum,map_mul,eval_C] using H.symm
theorem actual_normal_spin_derivative(x:Space→ℂ)(hx:x 3=0)(ψ:S32→P4)(h:reflectedSpin ψ):
 gate*ᵥspinEval x (spinD 3 ψ)= -(spinEval x (spinD 3 ψ)):=by
 funext s
 have H:=congrArg (pderiv (3:Space)) (h s)
 rw [true_reflect_derivative] at H
 have T:=congrArg (MvPolynomial.eval x) H
 simp only [map_mul,eval_C,true_fixed_evaluation x hx,map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add] at T
 simpa [spinEval,spinD,Matrix.mulVec,dotProduct,spaceSign] using T.symm
theorem actual_tangent_spin_derivative(x:Space→ℂ)(hx:x 3=0)(ψ:S32→P4)(h:reflectedSpin ψ)
 (μ:Space)(hμ:μ≠3):gateFix (spinEval x (spinD μ ψ)):=by
 change gate*ᵥspinEval x (spinD μ ψ)=_
 funext s
 have H:=congrArg (pderiv μ) (h s)
 rw [true_reflect_derivative] at H
 have T:=congrArg (MvPolynomial.eval x) H
 simp only [map_mul,eval_C,true_fixed_evaluation x hx,map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add] at T
 simpa [spinEval,spinD,Matrix.mulVec,dotProduct,spaceSign,hμ] using T.symm
lemma eval_coeff_smul(x:Space→ℂ)(c:ℂ)(f:P4):
 MvPolynomial.eval x (c • f)=c • MvPolynomial.eval x f:=by
 simpa only [smul_eq_mul] using MvPolynomial.smul_eval x f c
lemma deriv_coeff_smul(μ:Space)(c:ℂ)(f:P4):
 pderiv μ (c • f)=c • pderiv μ f:=by
 rw [MvPolynomial.smul_eq_C_mul f c,pderiv_C_mul,←MvPolynomial.smul_eq_C_mul]
lemma actual_eval_deltaGauge(x:Space→ℂ)(ε:V32)(ψ:S32→P4)(i:I10):
 MvPolynomial.eval x (deltaGauge ε ψ i)=deltaGauge ε (spinEval x ψ) i:=by
 unfold deltaGauge spinEval
 simp only [map_sum,eval_coeff_smul]
lemma actual_derivative_deltaGauge(μ:Space)(ε:V32)(ψ:S32→P4)(i:I10):
 pderiv μ (deltaGauge ε ψ i)=deltaGauge ε (spinD μ ψ) i:=by
 unfold deltaGauge spinD
 simp only [map_sum,deriv_coeff_smul]
theorem actual_delta_odd_value(x:Space→ℂ)(hx:x 3=0)(ε:V32)(e:gateFix ε)
 (ψ:S32→P4)(h:reflectedSpin ψ)(i:I10)(hi:reflection i=(-1:ℂ)):
 MvPolynomial.eval x (deltaGauge ε ψ i)=0:=by
 rw [actual_eval_deltaGauge]
 exact actual_odd_deltaGauge ε _ e (actual_spin_boundary x hx ψ h) i hi
theorem actual_delta_even_normal(x:Space→ℂ)(hx:x 3=0)(ε:V32)(e:gateFix ε)
 (ψ:S32→P4)(h:reflectedSpin ψ)(i:I10)(hi:reflection i=1):
 MvPolynomial.eval x (pderiv 3 (deltaGauge ε ψ i))=0:=by
 rw [actual_derivative_deltaGauge,actual_eval_deltaGauge]
 exact actual_even_deltaGauge_normal ε _ e (actual_normal_spin_derivative x hx ψ h) i hi
theorem actual_delta_odd_tangent(x:Space→ℂ)(hx:x 3=0)(ε:V32)(e:gateFix ε)
 (ψ:S32→P4)(h:reflectedSpin ψ)(i:I10)(hi:reflection i=(-1:ℂ))(μ:Space)(hμ:μ≠3):
 MvPolynomial.eval x (pderiv μ (deltaGauge ε ψ i))=0:=by
 rw [actual_derivative_deltaGauge,actual_eval_deltaGauge]
 exact actual_odd_deltaGauge ε _ e (actual_tangent_spin_derivative x hx ψ h μ hμ) i hi
#print axioms actual_delta_odd_tangent
#print axioms actual_spin_boundary
#print axioms actual_normal_spin_derivative
#print axioms actual_delta_odd_value
#print axioms actual_delta_even_normal
end AdS5CFT4.SUSY.IIBSpin.NSBoundary
