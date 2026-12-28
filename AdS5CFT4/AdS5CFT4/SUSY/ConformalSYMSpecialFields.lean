import AdS5CFT4.SUSY.ConformalSYMSpecialPolynomials
/-! Actual resulting S/S classical bosonic closure. Independent
pointwise evaluation recovers both original double local
spinor variations, including both essential scalar terms.
This is no assertion of closure on the full fermionic algebra. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin AdS5CFT4.Gauge

def polySpecialField(s η:V32)(A:Bosons N Poly4)(i:Label):Colour N Poly4:=
 (∑j:Label,polySpecialV s η j • tensor polChart A j i)+
 ∑a:ScalarLabel,polySpecialCorrection s η i a • A (.inr a)
def specialGaugeLie(s η:V32)(A:Bosons N Poly4)(μ:Space):Colour N Poly4:=
 translation polChart A (polySpecialV s η) (.inl μ)+
 ∑ν:Space,polChart.partialD μ (polySpecialV s η (.inl ν)) • A (.inl ν)

theorem special_gauge_closure(s η:V32)(A:Bosons N Poly4)(μ:Space):
 polySpecialField s η A (.inl μ)=
 specialGaugeLie s η A μ-coupled polChart A (.inl μ) (gaugeParameter A (polySpecialV s η)):=by
 unfold polySpecialField specialGaugeLie
 rw [variable_transport]
 change translation polChart A (polySpecialV s η) (.inl μ)+
  (∑j:Label,polChart.partialD μ (polySpecialV s η j) • A j)-
  coupled polChart A (.inl μ) (gaugeParameter A (polySpecialV s η))+
  (∑a:ScalarLabel,polySpecialCorrection s η (.inl μ) a • A (.inr a))=_
 rw [Fintype.sum_sum_type]
 simp_rw [d_poly_internal,neg_smul,Finset.sum_neg_distrib]
 abel

theorem special_scalar_closure(s η:V32)(A:Bosons N Poly4)(a:ScalarLabel):
 polySpecialField s η A (.inr a)=
 translation polChart A (polySpecialV s η) (.inr a)+
 polyWeyl s η • A (.inr a)-
 coupled polChart A (.inr a) (gaugeParameter A (polySpecialV s η)):=by
 unfold polySpecialField
 rw [variable_transport]
 simp [baseD,polySpecialCorrection,ite_smul,eq_comm]
 abel

theorem literal_special_bracket(s η:V32)(A:Bosons N Poly4)(x:Space→ℂ)(i:I10):
 evaluateColor x (polySpecialField s η A (labelEquiv i))=
 specialBracket s η x
   (fun j k=>evaluateColor x (tensor polChart A (labelEquiv j) (labelEquiv k)))
   (fun a=>evaluateColor x (A (.inr a))) i:=by
 rw [actual_special_bracket]
 · ext a b
   simp only [evaluateColor,polySpecialField,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
     smul_eq_mul,map_add,map_sum,map_mul,eval_poly_correction,eval_poly_specialV,Equiv.symm_apply_apply]
   apply congrArg (fun z:ℂ=>z+∑k:ScalarLabel,specialCorrection s η x i k*MvPolynomial.eval x (A (.inr k) a b))
   exact (Equiv.sum_comp labelEquiv
    (fun j:Label=>specialV s η x (labelEquiv.symm j)*
     MvPolynomial.eval x (tensor polChart A j (labelEquiv i) a b))).symm.trans (by simp only [Equiv.symm_apply_apply])
 · intro j k
   rw [tensor_skew polChart A (labelEquiv k) (labelEquiv j)]
   ext a b;simp [evaluateColor]
 · intro j
   rw [tensor_diag]
   ext a b;simp [evaluateColor]
#print axioms special_gauge_closure
#print axioms special_scalar_closure
#print axioms literal_special_bracket
end AdS5CFT4.SUSY.ClassicalSYM
