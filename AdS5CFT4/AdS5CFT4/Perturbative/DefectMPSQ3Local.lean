import AdS5CFT4.Perturbative.DefectFunnelMPS
import AdS5CFT4.Perturbative.XYBilocalSites

/-! Actual D3-D5 finite-k two-scalar MPS and the nearest
three-site odd conserved charge of the XXX chain:
local commutator of adjacent exchanges. The following
matrix insertion identity is derived from the actual
Nahm generators, reducing the global action to a cyclic
telescoping trace. No all-odd-charge condition is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectMPS
open Matrix AdS5CFT4.Localization.RankJumpNahm
open Complex

theorem comm_flip {k:ℕ}(A B:M k):AdS5CFT4.Localization.RankJumpNahm.comm A B= -AdS5CFT4.Localization.RankJumpNahm.comm B A:=by unfold AdS5CFT4.Localization.RankJumpNahm.comm; abel
theorem comm_scalar_right {k:ℕ}(A B:M k)(z:ℂ):AdS5CFT4.Localization.RankJumpNahm.comm A (z•B)=z•AdS5CFT4.Localization.RankJumpNahm.comm A B:=by
  simp [AdS5CFT4.Localization.RankJumpNahm.comm,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem XXY(k:ℕ):AdS5CFT4.Localization.RankJumpNahm.comm (X k) (AdS5CFT4.Localization.RankJumpNahm.comm (X k) (Y k))=Y k:=by
  rw [XY,comm_scalar_right,comm_flip (X k) (Z k),ZX,smul_neg,smul_smul,Complex.I_mul_I]
  simp
theorem YYX(k:ℕ):AdS5CFT4.Localization.RankJumpNahm.comm (Y k) (AdS5CFT4.Localization.RankJumpNahm.comm (Y k) (X k))=X k:=by
  rw [comm_flip (Y k) (X k),XY,←neg_smul,comm_scalar_right,YZ,smul_smul,neg_mul,Complex.I_mul_I]
  simp

def insertion(k:ℕ)(a b:Bool):M k:=if a=b then 1 else AdS5CFT4.Localization.RankJumpNahm.comm (generator k a) (generator k b)

theorem repeated_left{k:ℕ}(A B:M k)(H:AdS5CFT4.Localization.RankJumpNahm.comm A (AdS5CFT4.Localization.RankJumpNahm.comm A B)=B):
    B*A*A-A*B*A=B-A*AdS5CFT4.Localization.RankJumpNahm.comm A B:=by
  calc _=AdS5CFT4.Localization.RankJumpNahm.comm A (AdS5CFT4.Localization.RankJumpNahm.comm A B)-A*AdS5CFT4.Localization.RankJumpNahm.comm A B:=by unfold AdS5CFT4.Localization.RankJumpNahm.comm;noncomm_ring
       _=_:=by rw [H]

theorem repeated_right{k:ℕ}(A B:M k)(H:AdS5CFT4.Localization.RankJumpNahm.comm B (AdS5CFT4.Localization.RankJumpNahm.comm B A)=A):
    B*A*B-B*B*A=AdS5CFT4.Localization.RankJumpNahm.comm A B*B-A:=by
  calc _=AdS5CFT4.Localization.RankJumpNahm.comm A B*B-AdS5CFT4.Localization.RankJumpNahm.comm B (AdS5CFT4.Localization.RankJumpNahm.comm B A):=by unfold AdS5CFT4.Localization.RankJumpNahm.comm;noncomm_ring
       _=_:=by rw [H]

/-- Exact action of the *difference of the two opposite
three-cycles*, before tracing, is a finite-color insertion
at the first bond minus the same insertion at the next.
It is not just a consequence of impurity parity. -/
theorem actual_three_site(k:ℕ)(a b c:Bool):
    generator k c*generator k a*generator k b-
      generator k b*generator k c*generator k a=
      insertion k a b*generator k c-generator k a*insertion k b c:=by
  cases a <;>cases b <;>cases c <;>simp only [insertion,generator,Bool.false_eq_true,
    Bool.true_eq_false,ite_false,ite_true,one_mul,mul_one]
  · simp
  · exact repeated_left (X k) (Y k) (XXY k)
  · unfold AdS5CFT4.Localization.RankJumpNahm.comm;noncomm_ring
  · exact repeated_right (X k) (Y k) (YYX k)
  · exact repeated_right (Y k) (X k) (XXY k)
  · unfold AdS5CFT4.Localization.RankJumpNahm.comm;noncomm_ring
  · exact repeated_left (Y k) (X k) (YYX k)
  · simp

theorem local_traced(k:ℕ)(a b c:Bool)(tail:Word):
    mps k (c::a::b::tail)-mps k (b::c::a::tail)=
      (insertion k a b*generator k c*chainProduct k tail).trace-
      (insertion k b c*chainProduct k tail*generator k a).trace:=by
  have H:=congrArg (fun A:M k=>(A*chainProduct k tail).trace) (actual_three_site k a b c)
  simp only [sub_mul,Matrix.trace_sub,mul_assoc] at H
  have A : (generator k a*(insertion k b c*chainProduct k tail)).trace=
      ((insertion k b c*chainProduct k tail)*generator k a).trace:=Matrix.trace_mul_comm _ _
  rw [A] at H
  simpa [mps,chainProduct,mul_assoc] using H

#print axioms actual_three_site
#print axioms local_traced
end AdS5CFT4.Perturbative.DefectMPS
