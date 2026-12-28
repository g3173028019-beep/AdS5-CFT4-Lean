import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! Euclidean two-forms in the oriented orthonormal coframe of four
actual spacetime coordinates. Slots are the ascending pairs
01,02,03,12,13,23; * sends each wedge basis element to its signed
complement by the volume orientation 0123. These are not six scalar
labels in the untwisted theory. -/
noncomputable section
namespace AdS5CFT4.SUSY.KapustinWitten
abbrev Ix:=Fin 4
abbrev PairIx:=Fin 6
abbrev Two (V:Type*):=PairIx→V
def row:PairIx→Ix:=![0,0,0,1,1,2]
def col:PairIx→Ix:=![1,2,3,2,3,3]

variable {V:Type*} [AddCommGroup V]
def slots (B:Ix→Ix→V):Two V:=fun k=>B (row k) (col k)
def star2 (B:Two V):Two V:=![B 5,-B 4,B 3,B 2,-B 1,B 0]
def liftTwo (B:Two V) (i j:Ix):V:=
 ∑ k:PairIx,if i=row k ∧ j=col k then B k
 else if j=row k ∧ i=col k then -B k else 0
lemma lift_slots (B:Two V):slots (liftTwo B)=B:=by
 funext k; fin_cases k <;>simp [slots,liftTwo,row,col,Fin.sum_univ_succ]
lemma reconstruct (B:Ix→Ix→V)(skew:∀i j,B j i= -B i j)
 (diag:∀i,B i i=0) (i j:Ix):liftTwo (slots B) i j=B i j:=by
 fin_cases i <;>fin_cases j <;>
 simp [liftTwo,slots,row,col,Fin.sum_univ_succ,diag] <;> exact (skew _ _).symm
lemma slots_faithful (B:Ix→Ix→V)(skew:∀i j,B j i= -B i j)
 (diag:∀i,B i i=0):slots B=0 ↔ ∀i j,B i j=0:=by
 constructor
 · intro h i j
   rw [←reconstruct B skew diag,h]
   simp [liftTwo]
 · intro h; funext k; exact h _ _
@[simp] lemma star2_star2 (B:Two V):star2 (star2 B)=B:=by
 funext k;fin_cases k <;>simp [star2,add_comm]
@[simp] lemma star2_add (B C:Two V):star2 (B+C)=star2 B+star2 C:=by
 funext k;fin_cases k <;>simp [star2,add_comm]
@[simp] lemma star2_sub (B C:Two V):star2 (B-C)=star2 B-star2 C:=by
 funext k;fin_cases k <;>simp [star2,neg_sub,sub_eq_add_neg,add_comm]

variable [Module ℂ V]
@[simp] lemma star2_smul (t:ℂ)(B:Two V):star2 (t • B)=t • star2 B:=by
 funext k;fin_cases k <;>simp [star2,add_comm]
def selfDual (B:Two V):Two V:=(1/2:ℂ) • (B+star2 B)
def antiDual (B:Two V):Two V:=(1/2:ℂ) • (B-star2 B)
lemma star_self (B:Two V):star2 (selfDual B)=selfDual B:=by
 simp [selfDual,add_comm]
lemma star_anti (B:Two V):star2 (antiDual B)= -antiDual B:=by
 simp only [antiDual,star2_smul,star2_sub,star2_star2]; module
lemma split_two (B:Two V):selfDual B+antiDual B=B:=by
 unfold selfDual antiDual
 module
lemma proj_zero_iff (B:Two V):selfDual B=0 ∧ antiDual B=0 ↔ B=0:=by
 constructor
 · rintro ⟨h,g⟩
   rw [←split_two B,h,g,add_zero]
 · intro h; simp [h,selfDual,antiDual,star2]

/-- Equations (3.29) of Kapustin–Witten hep-th/0604151v3 are the
source SUSY-variation input, not here derived from the twisted QFT. -/
def KW (t:ℂ)(X Y:Two V):Prop:=
 selfDual (X+t • Y)=0 ∧ antiDual (X-t⁻¹ • Y)=0
theorem complex_branch (X Y:Two V):KW Complex.I X Y ↔ X+Complex.I • Y=0:=by
 have Iinv:Complex.I⁻¹= -Complex.I:=by
  apply inv_eq_of_mul_eq_one_left
  simp [Complex.I_mul_I]
 unfold KW
 rw [Iinv,neg_smul,sub_neg_eq_add]
 exact proj_zero_iff _
theorem complex_branch_neg (X Y:Two V):KW (-Complex.I) X Y ↔ X-Complex.I • Y=0:=by
 have Iinv:(-Complex.I)⁻¹= Complex.I:=by
  apply inv_eq_of_mul_eq_one_left
  simp [Complex.I_mul_I]
 unfold KW
 rw [Iinv,neg_smul,←sub_eq_add_neg]
 exact proj_zero_iff _
#print axioms reconstruct
#print axioms complex_branch
#print axioms complex_branch_neg
end AdS5CFT4.SUSY.KapustinWitten
