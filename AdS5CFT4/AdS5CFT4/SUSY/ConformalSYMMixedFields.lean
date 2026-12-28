import AdS5CFT4.SUSY.ConformalSYMMixedGeometry
import AdS5CFT4.SUSY.ConformalSYMVariableGauge
/-! Genuine polynomial-field closure of one classical P and one
classical S supercharge on the original finite-colour bosonic
connection. All derivatives use the actual MvPolynomial chart;
the artificial internal slots have identically zero derivative. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin AdS5CFT4.Gauge

abbrev Poly4:=MvPolynomial Space ℂ
abbrev polChart:Chart Poly4:=polynomialChart ℂ
abbrev constantPoly(z:ℂ):Poly4:=MvPolynomial.C z
def polyMixedV(s η:V32)(j:Label):Poly4:=
 ∑μ:Space,MvPolynomial.X μ * constantPoly (mixedVcoeff s η (labelEquiv.symm j) μ)
def polyMixedField(s η:V32)(A:Bosons N Poly4)(i:Label):Colour N Poly4:=
 (∑j:Label,polyMixedV s η j • tensor polChart A j i)+
 ∑a:ScalarLabel,constantPoly (scalarCorrectionCoeff s η (labelEquiv.symm i) a) • A (.inr a)

lemma actual_velocity_poly_derivative(s η:V32)(j:Label)(μ:Space):
 polChart.partialD μ (polyMixedV s η j)=constantPoly (mixedVcoeff s η (labelEquiv.symm j) μ):=by
 change MvPolynomial.pderiv μ (polyMixedV s η j)=_
 unfold polyMixedV
 simp only [map_sum,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,mul_zero,add_zero,MvPolynomial.pderiv_X]
 simp [Pi.single_apply,eq_comm]

def gaugeLie(s η:V32)(A:Bosons N Poly4)(μ:Space):Colour N Poly4:=
 translation polChart A (polyMixedV s η) (.inl μ)+
 ∑ν:Space,constantPoly (mixedVcoeff s η (extIndex ν) μ) • A (.inl ν)

theorem mixed_gauge_closure(s η:V32)(A:Bosons N Poly4)(μ:Space):
 polyMixedField s η A (.inl μ)=
 gaugeLie s η A μ-coupled polChart A (.inl μ) (gaugeParameter A (polyMixedV s η)):=by
 unfold polyMixedField gaugeLie
 rw [variable_transport]
 change translation polChart A (polyMixedV s η) (.inl μ)+
   (∑j:Label,polChart.partialD μ (polyMixedV s η j) • A j)-
   coupled polChart A (.inl μ) (gaugeParameter A (polyMixedV s η))+
   (∑a:ScalarLabel,constantPoly (scalarCorrectionCoeff s η (extIndex μ) a) • A (.inr a))=_
 simp_rw [actual_velocity_poly_derivative]
 rw [Fintype.sum_sum_type]
 have E:(∑a:ScalarLabel,constantPoly (scalarCorrectionCoeff s η (extIndex μ) a) • A (.inr a))=
   -(∑a:ScalarLabel,constantPoly (mixedVcoeff s η (intIndex a) μ) • A (.inr a)):=by
  simp_rw [external_internal_cancel,map_neg,neg_smul,Finset.sum_neg_distrib]
 rw [E]
 abel

theorem correction_sum(s η:V32)(A:Bosons N Poly4)(a:ScalarLabel):
 (∑b:ScalarLabel,constantPoly (scalarCorrectionCoeff s η (intIndex a) b) • A (.inr b))=
 constantPoly (scaleCoeff s η) • A (.inr a)+
 ∑b:ScalarLabel,constantPoly (scalarRotation s η a b) • A (.inr b):=by
 unfold scalarRotation
 simp only [map_sub,sub_smul,Finset.sum_sub_distrib]
 have E:(∑b:ScalarLabel,constantPoly (if a=b then scaleCoeff s η else 0) • A (.inr b))=
  constantPoly (scaleCoeff s η) • A (.inr a):=by
  simp [apply_ite,eq_comm,constantPoly]
 rw [E];abel

theorem mixed_scalar_closure(s η:V32)(A:Bosons N Poly4)(a:ScalarLabel):
 polyMixedField s η A (.inr a)=
 translation polChart A (polyMixedV s η) (.inr a)+
 constantPoly (scaleCoeff s η) • A (.inr a)+
 (∑b:ScalarLabel,constantPoly (scalarRotation s η a b) • A (.inr b))-
 coupled polChart A (.inr a) (gaugeParameter A (polyMixedV s η)):=by
 unfold polyMixedField
 rw [variable_transport,correction_sum]
 simp [baseD]
 abel

def evaluateColor(x:Space→ℂ)(A:Colour N Poly4):Colour N ℂ:=
 fun i j=>MvPolynomial.eval x (A i j)
lemma poly_velocity_read(s η:V32)(x:Space→ℂ)(j:Label):
 MvPolynomial.eval x (polyMixedV s η j)=velocity s (confParameter x η) (labelEquiv.symm j):=by
 rw [actual_mixed_velocity]
 simp [polyMixedV]

theorem literal_pointwise_bracket(s η:V32)(A:Bosons N Poly4)(x:Space→ℂ)(i:I10):
 evaluateColor x (polyMixedField s η A (labelEquiv i))=
 mixedBracket s η x
   (fun j k=>evaluateColor x (tensor polChart A (labelEquiv j) (labelEquiv k)))
   (fun a=>evaluateColor x (A (.inr a))) i:=by
 rw [actual_mixed_bracket]
 · ext a b
   simp only [evaluateColor,polyMixedField,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
     smul_eq_mul,map_add,map_sum,map_mul,MvPolynomial.eval_C,poly_velocity_read,Equiv.symm_apply_apply]
   apply congrArg (fun z:ℂ=>z + ∑k:ScalarLabel,scalarCorrectionCoeff s η i k * MvPolynomial.eval x (A (.inr k) a b))
   exact (Equiv.sum_comp labelEquiv
    (fun j:Label=>velocity s (confParameter x η) (labelEquiv.symm j)*
     MvPolynomial.eval x (tensor polChart A j (labelEquiv i) a b))).symm.trans (by simp only [Equiv.symm_apply_apply])
 · intro j k
   rw [tensor_skew polChart A (labelEquiv k) (labelEquiv j)]
   ext a b;simp [evaluateColor]
 · intro j
   rw [tensor_diag]
   ext a b;simp [evaluateColor]
#print axioms actual_velocity_poly_derivative
#print axioms mixed_gauge_closure
#print axioms mixed_scalar_closure
#print axioms literal_pointwise_bracket
end AdS5CFT4.SUSY.ClassicalSYM
