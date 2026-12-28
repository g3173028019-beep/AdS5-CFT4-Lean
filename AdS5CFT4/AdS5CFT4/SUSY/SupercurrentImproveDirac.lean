import AdS5CFT4.SUSY.SupercurrentImproveCurrent
import AdS5CFT4.SUSY.MWGauginoColorClosure
/-! Actual finite-colour interacting Dirac equation turns
the scalar-times-fermion derivative in the improvement
into the internal commutator term. This uses the original
adjoint bracket, trace cyclicity, and the actual 10d
Clifford representation; no free-field substitution. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin AdS5CFT4.Gauge MWGaugino
variable {N:ℕ}

lemma traceSpin_bracket(A B:Colour N ℂ)(P:ColorSpin N):
 traceSpin A (fun s=>bracket B (P s))=traceSpin (bracket A B) P:=by
 funext s
 unfold traceSpin AdS5CFT4.Gauge.bracket
 rw [mul_sub,sub_mul,Matrix.trace_sub,Matrix.trace_sub,←mul_assoc A B (P s),←mul_assoc A (P s) B,Matrix.trace_mul_comm (A*P s) B,←mul_assoc B A (P s)]

lemma trace_dirac(A:Colour N ℂ)(D:ColorJets N):
 traceSpin A (colorDirac D)=∑i:I10,g10 i*ᵥ traceSpin A (D i):=by
 funext s
 unfold traceSpin colorDirac
 simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]

lemma traceDirac_zero(A:Colour N ℂ)(D:ColorJets N)(eom:∀s,colorDirac D s=0):
 (∑i:I10,g10 i*ᵥ traceSpin A (D i))=0:=by
 rw [←trace_dirac]
 funext s
 simp [traceSpin,eom]

lemma split_traceDirac(A:Colour N ℂ)(D:ColorJets N)(eom:∀s,colorDirac D s=0):
 (∑μ:Space,g10 (extIndex μ)*ᵥ traceSpin A (D (extIndex μ)))+
 (∑b:ScalarLabel,g10 (intIndex b)*ᵥ traceSpin A (D (intIndex b)))=0:=by
 have H:=traceDirac_zero A D eom
 have E:=Equiv.sum_comp labelEquiv
   (fun i:Label=>g10 (labelEquiv.symm i)*ᵥ traceSpin A (D (labelEquiv.symm i)))
 simp only [Equiv.symm_apply_apply] at E
 rw [E,Fintype.sum_sum_type] at H
 exact H
lemma transfer_scalar_dirac(Φ:ScalarLabel→Colour N ℂ)(P:ColorSpin N)(D:ColorJets N)
 (eom:∀s,colorDirac D s=0)(inner:∀b s,D (intIndex b) s=bracket (Φ b) (P s))(a:ScalarLabel):
 (∑μ:Space,(g10 (extIndex μ)*g10 (intIndex a))*ᵥ traceSpin (Φ a) (D (extIndex μ)))=
 ∑b:ScalarLabel,(g10 (intIndex a)*g10 (intIndex b))*ᵥ traceSpin (bracket (Φ a) (Φ b)) P:=by
 have H:=split_traceDirac (Φ a) D eom
 calc
  _= -(g10 (intIndex a)*ᵥ (∑μ:Space,g10 (extIndex μ)*ᵥ traceSpin (Φ a) (D (extIndex μ)))):=by
    rw [Matrix.mulVec_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro μ _
    rw [Matrix.mulVec_mulVec,ext_anti_int,Matrix.neg_mulVec,neg_neg]
  _=g10 (intIndex a)*ᵥ (∑b:ScalarLabel,g10 (intIndex b)*ᵥ traceSpin (Φ a) (D (intIndex b))):=by
    rw [eq_neg_of_add_eq_zero_left H,Matrix.mulVec_neg,neg_neg]
  _=_:=by
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl;intro b _
    rw [Matrix.mulVec_mulVec]
    have E:D (intIndex b)=fun s=>bracket (Φ b) (P s):=funext (inner b)
    rw [E,traceSpin_bracket]

def scalarDerivativeSpin(Φ:ScalarLabel→Colour N ℂ)(D:ColorJets N):V32:=
 ∑μ:Space,∑a:ScalarLabel,(g10 (extIndex μ)*g10 (intIndex a))*ᵥ traceSpin (Φ a) (D (extIndex μ))
theorem actual_scalar_derivative_trace(Φ:ScalarLabel→Colour N ℂ)(F:I10→I10→Colour N ℂ)
 (P:ColorSpin N)(D:ColorJets N)(eom:∀s,colorDirac D s=0)
 (inner:∀b s,D (intIndex b) s=bracket (Φ b) (P s))
 (ff:∀a b,F (intIndex a) (intIndex b)=bracket (Φ a) (Φ b)):
 scalarDerivativeSpin Φ D=internalSpin F P:=by
 unfold scalarDerivativeSpin internalSpin
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro a _
 rw [transfer_scalar_dirac Φ P D eom inner a]
 simp_rw [ff]
#print axioms traceSpin_bracket
#print axioms trace_dirac
#print axioms actual_scalar_derivative_trace
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
