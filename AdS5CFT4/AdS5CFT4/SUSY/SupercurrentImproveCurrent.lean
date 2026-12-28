import AdS5CFT4.SUSY.SupercurrentImproveClifford
/-! Original canonical finite-colour gaugino-linear
supercurrent j^μ=(1/2) Tr(F_{ij} Γ^i Γ^j Γ^μ ψ).
Here ψ denotes the ordinary coefficient of an odd generator;
all formulas are linear in it and hence apply coefficientwise.
The actual trace has inhomogeneous scalar-gradient and scalar
commutator terms, which must be cancelled by improvement. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin AdS5CFT4.Gauge
variable {N:ℕ}
abbrev ColorSpin(N:ℕ):=S32→Colour N ℂ
def traceSpin(A:Colour N ℂ)(P:ColorSpin N):V32:=fun s=>Matrix.trace (A*P s)
lemma traceSpin_neg(A:Colour N ℂ)(P:ColorSpin N):traceSpin (-A) P= -traceSpin A P:=by
 funext s;simp [traceSpin]
lemma traceSpin_zero(P:ColorSpin N):traceSpin 0 P=0:=by
 funext s;simp [traceSpin]

def gammaTrace(J:Space→V32):V32:=∑μ:Space,lowerGamma (extIndex μ)*ᵥ J μ
def canonicalCurrent(F:I10→I10→Colour N ℂ)(P:ColorSpin N)(μ:Space):V32:=
 (1/2:ℂ) • ∑i:I10,∑j:I10,(g10 i*g10 j*g10 (extIndex μ))*ᵥ traceSpin (F i j) P
def gammaTensor(i j:I10):M32:=∑μ:Space,lowerGamma (extIndex μ)*g10 i*g10 j*g10 (extIndex μ)
def gammaPiece(F:I10→I10→Colour N ℂ)(P:ColorSpin N)(i j:I10):V32:=
 gammaTensor i j *ᵥ traceSpin (F i j) P
def mixedSpin(F:I10→I10→Colour N ℂ)(P:ColorSpin N):V32:=
 ∑μ:Space,∑a:ScalarLabel,(g10 (extIndex μ)*g10 (intIndex a))*ᵥ traceSpin (F (extIndex μ) (intIndex a)) P
def internalSpin(F:I10→I10→Colour N ℂ)(P:ColorSpin N):V32:=
 ∑a:ScalarLabel,∑b:ScalarLabel,(g10 (intIndex a)*g10 (intIndex b))*ᵥ traceSpin (F (intIndex a) (intIndex b)) P

lemma gamma_canonical_reordered(F:I10→I10→Colour N ℂ)(P:ColorSpin N):
 gammaTrace (canonicalCurrent F P)=(1/2:ℂ) • ∑i:I10,∑j:I10,gammaPiece F P i j:=by
 unfold gammaTrace canonicalCurrent gammaPiece gammaTensor
 simp only [Matrix.mulVec_smul,Matrix.mulVec_sum,Matrix.mulVec_mulVec,Matrix.sum_mulVec,←mul_assoc,←Finset.smul_sum]
 apply congrArg (fun v:V32=>(1/2:ℂ) • v)
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro i _
 rw [Finset.sum_comm]

lemma gammaTensor_mixed_reverse(a:ScalarLabel)(μ:Space):
 gammaTensor (intIndex a) (extIndex μ)=(2:ℂ) • (g10 (intIndex a)*g10 (extIndex μ)):=by
 unfold gammaTensor
 rw [actual_gamma_trace_pair,extFlag_internal,extFlag_external]
 module
lemma piece_external_zero(F:I10→I10→Colour N ℂ)(P:ColorSpin N)
 (diag:∀i,F i i=0)(μ ν:Space):gammaPiece F P (extIndex μ) (extIndex ν)=0:=by
 unfold gammaPiece gammaTensor
 by_cases h:μ=ν
 · subst ν;rw [diag,traceSpin_zero,Matrix.mulVec_zero]
 · rw [gamma_trace_external μ ν h,Matrix.zero_mulVec]
lemma piece_mixed(F:I10→I10→Colour N ℂ)(P:ColorSpin N)(μ:Space)(a:ScalarLabel):
 gammaPiece F P (extIndex μ) (intIndex a)=
 (2:ℂ) • ((g10 (extIndex μ)*g10 (intIndex a))*ᵥ traceSpin (F (extIndex μ) (intIndex a)) P):=by
 unfold gammaPiece gammaTensor
 rw [gamma_trace_mixed,Matrix.smul_mulVec]
lemma piece_reverse(F:I10→I10→Colour N ℂ)(P:ColorSpin N)
 (sk:∀i j,F j i= -F i j)(μ:Space)(a:ScalarLabel):
 gammaPiece F P (intIndex a) (extIndex μ)=gammaPiece F P (extIndex μ) (intIndex a):=by
 rw [piece_mixed]
 unfold gammaPiece
 rw [gammaTensor_mixed_reverse,ext_anti_int,sk,traceSpin_neg,Matrix.smul_mulVec,Matrix.neg_mulVec,Matrix.mulVec_neg,neg_neg]
lemma piece_internal(F:I10→I10→Colour N ℂ)(P:ColorSpin N)(a b:ScalarLabel):
 gammaPiece F P (intIndex a) (intIndex b)=
 (4:ℂ) • ((g10 (intIndex a)*g10 (intIndex b))*ᵥ traceSpin (F (intIndex a) (intIndex b)) P):=by
 unfold gammaPiece gammaTensor
 rw [gamma_trace_internal,Matrix.smul_mulVec]

theorem actual_canonical_trace(F:I10→I10→Colour N ℂ)(P:ColorSpin N)
 (sk:∀i j,F j i= -F i j)(diag:∀i,F i i=0):
 gammaTrace (canonicalCurrent F P)=(2:ℂ) • (mixedSpin F P+internalSpin F P):=by
 rw [gamma_canonical_reordered]
 have E:(∑i:I10,∑j:I10,gammaPiece F P i j)=∑i:Label,∑j:Label,
     gammaPiece F P (labelEquiv.symm i) (labelEquiv.symm j):=by
  have H:=Equiv.sum_comp labelEquiv (fun i:Label=>∑j:I10,gammaPiece F P (labelEquiv.symm i) j)
  simp only [Equiv.symm_apply_apply] at H
  rw [H]
  apply Finset.sum_congr rfl;intro i _
  have J:=Equiv.sum_comp labelEquiv (fun j:Label=>gammaPiece F P (labelEquiv.symm i) (labelEquiv.symm j))
  simpa only [Equiv.symm_apply_apply] using J
 rw [E,Fintype.sum_sum_type]
 simp_rw [Fintype.sum_sum_type]
 change (1/2:ℂ) • ((∑μ:Space,((∑ν:Space,gammaPiece F P (extIndex μ) (extIndex ν))+
     (∑a:ScalarLabel,gammaPiece F P (extIndex μ) (intIndex a))))+
   (∑a:ScalarLabel,((∑μ:Space,gammaPiece F P (intIndex a) (extIndex μ))+
     (∑b:ScalarLabel,gammaPiece F P (intIndex a) (intIndex b)))))=_
 simp_rw [piece_external_zero F P diag,Finset.sum_const_zero,zero_add,Finset.sum_add_distrib,piece_reverse F P sk]
 have H:(∑a:ScalarLabel,∑μ:Space,gammaPiece F P (extIndex μ) (intIndex a))=
    ∑μ:Space,∑a:ScalarLabel,gammaPiece F P (extIndex μ) (intIndex a):=Finset.sum_comm
 rw [H]
 simp_rw [piece_mixed,piece_internal,←Finset.smul_sum]
 change (1/2:ℂ) • ((2:ℂ) • mixedSpin F P+((2:ℂ) • mixedSpin F P+(4:ℂ) • internalSpin F P))=_
 module
#print axioms gamma_canonical_reordered
#print axioms actual_canonical_trace
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
