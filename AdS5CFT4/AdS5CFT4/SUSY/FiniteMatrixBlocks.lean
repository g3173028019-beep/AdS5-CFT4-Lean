import AdS5CFT4.SUSY.FiniteMatrixProjection
import Mathlib.Data.Matrix.Basis
/-! Literal input/output column blocks of an arbitrary matrix-space
linear operator. Commuting left multiplication is precisely
commutation of all of its square matrix blocks. -/
noncomputable section
namespace AdS5CFT4.SUSY.FiniteMatrixProjection
open Matrix Finset
open scoped Classical BigOperators Matrix

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def block (Q:Mat ι→ₗ[ℂ]Mat ι) (i j:ι) : Mat ι :=
  Matrix.of (fun a b=>(Q (Matrix.single b j 1)) a i)

lemma read_blocks (Q:Mat ι→ₗ[ℂ]Mat ι) (M:Mat ι) (a i:ι) :
    Q M a i=∑j:ι,(block Q i j*M) a j := by
  have H:M=∑b:ι,∑j:ι,M b j • Matrix.single b j 1 := by
    conv_lhs=>rw [matrix_eq_sum_single M]
    simp [Matrix.smul_single]
  conv_lhs=>rw [H]
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,block,Matrix.of_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro b _
  exact mul_comm _ _

lemma read_left_single (A:Mat ι) (b j u v:ι) :
    (A*Matrix.single b j (1:ℂ):Mat ι) u v=if v=j then A u b else 0 := by
  by_cases H:v=j
  · subst v;simp
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ H,if_neg H]

theorem commuting_blocks (Q:Mat ι→ₗ[ℂ]Mat ι) (A:Mat ι)
    (H:∀M,Q (A*M)=A*Q M) (i j:ι) :
    Commute A (block Q i j) := by
  ext a b
  have E:=congrArg (fun M:Mat ι=>M a i) (H (Matrix.single b j 1))
  rw [read_blocks] at E
  have R (v:ι):((block Q i v*(A*Matrix.single b j (1:ℂ))):Mat ι) a v=
      ∑u:ι,Q (Matrix.single u v 1) a i * (if v=j then A u b else 0) := by
    rw [Matrix.mul_apply]
    simp only [read_left_single,block,Matrix.of_apply]
  simp only [R] at E
  simp only [Matrix.mul_apply,block,Matrix.of_apply] at E ⊢
  have S (v:ι):(∑u:ι,Q (Matrix.single u v 1) a i * (if v=j then A u b else 0))=
      if v=j then ∑u:ι,Q (Matrix.single u v 1) a i*A u b else 0 := by
    by_cases h:v=j <;> simp [h]
  simp_rw [S] at E
  rw [sum_ite_eq',if_pos (mem_univ _)] at E
  exact E.symm

theorem commuting_from_blocks (Q:Mat ι→ₗ[ℂ]Mat ι) (A:Mat ι)
    (H:∀i j,Commute A (block Q i j)) (M:Mat ι) :
    Q (A*M)=A*Q M := by
  ext a i
  calc
    Q (A*M) a i=∑j:ι,(block Q i j*(A*M)) a j:=read_blocks _ _ _ _
    _=∑j:ι,(A*(block Q i j*M)) a j:=by
      apply sum_congr rfl
      intro j _
      rw [←Matrix.mul_assoc,←(H i j).eq,Matrix.mul_assoc]
    _=∑j:ι,∑b:ι,A a b*(block Q i j*M) b j:=by simp only [Matrix.mul_apply]
    _=∑b:ι,∑j:ι,A a b*(block Q i j*M) b j:=sum_comm
    _=(A*Q M) a i:=by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro b _
      rw [read_blocks,mul_sum]

#print axioms read_blocks
#print axioms commuting_blocks
#print axioms commuting_from_blocks
end AdS5CFT4.SUSY.FiniteMatrixProjection
