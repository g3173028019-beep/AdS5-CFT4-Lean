import AdS5CFT4.Moduli.CoulombBlockOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Complex.Basic
/-! Actual finite-dimensional W-bifundamental colour trace.
Associate a rectangular colour matrix with its literal pair-index
vector and represent its true left-right actions. The right factor
is transposed (composition reverses the ordinary right matrices).
No need for commutation of different matrices within one factor. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombBlock.LoopColor
open Matrix Finset
open scoped Matrix Kronecker BigOperators

abbrev Mat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
abbrev Rect(N M:ℕ):=Matrix (Fin N) (Fin M) ℂ
abbrev Pair(N M:ℕ):=Fin N×Fin M
abbrev End(N M:ℕ):=Matrix (Pair N M) (Pair N M) ℂ

def flatten {N M:ℕ}(Z:Rect N M):Pair N M→ℂ:=fun ij=>Z ij.1 ij.2
def L {N:ℕ}(M:ℕ)(A:Mat N):End N M:=A ⊗ₖ (1:Mat M)
def R {M:ℕ}(N:ℕ)(B:Mat M):End N M:=(1:Mat N) ⊗ₖ Bᵀ

theorem actual_left {N M:ℕ}(A:Mat N)(Z:Rect N M):L M A *ᵥ flatten Z=flatten (A*Z):=by
  funext x
  rcases x with ⟨i,j⟩
  simp [L,flatten,Matrix.mulVec,Matrix.mul_apply,dotProduct,Fintype.sum_prod_type,
    kroneckerMap_apply,Matrix.one_apply,mul_ite,ite_mul]

theorem actual_right {N M:ℕ}(B:Mat M)(Z:Rect N M):R N B *ᵥ flatten Z=flatten (Z*B):=by
  funext x
  rcases x with ⟨i,j⟩
  simp [R,flatten,Matrix.mulVec,Matrix.mul_apply,dotProduct,Fintype.sum_prod_type,
    kroneckerMap_apply,Matrix.one_apply,mul_ite,ite_mul,mul_comm]

def adjOp {N M:ℕ}(A:Mat N)(B:Mat M):End N M:=L M A-R N B

theorem actual_original_adj {N M:ℕ}(A:Mat N)(B:Mat M)(Z:Rect N M):
    adjOp A B *ᵥ flatten Z=flatten (rectAdj A B Z):=by
  rw [adjOp,Matrix.sub_mulVec,actual_left,actual_right]
  rfl

theorem left_mul {N:ℕ}(M:ℕ)(A B:Mat N):L M A*L M B=L M (A*B):=by
  unfold L
  rw [←mul_kronecker_mul,Matrix.one_mul]

theorem right_mul {M:ℕ}(N:ℕ)(A B:Mat M):R N A*R N B=R N (B*A):=by
  unfold R
  rw [←mul_kronecker_mul,Matrix.one_mul,Matrix.transpose_mul]

theorem left_right {N M:ℕ}(A:Mat N)(B:Mat M):L M A*R N B=A ⊗ₖ Bᵀ:=by
  unfold L R
  rw [←mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

theorem right_left {N M:ℕ}(A:Mat N)(B:Mat M):R N B*L M A=A ⊗ₖ Bᵀ:=by
  unfold L R
  rw [←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem left_right_commute {N M:ℕ}(A:Mat N)(B:Mat M):Commute (L M A) (R N B):=by
  show L M A*R N B=R N B*L M A
  rw [left_right,right_left]

theorem actual_pair_trace {N M:ℕ}(A:Mat N)(B:Mat M):
    (L M A*R N B).trace=A.trace*B.trace:=by
  rw [left_right,trace_kronecker,trace_transpose]

theorem two_two_ordered {N M:ℕ}(A C:Mat N)(B D:Mat M):
    (L M A*L M C*R N B*R N D).trace=(A*C).trace*(B*D).trace:=by
  rw [left_mul,Matrix.mul_assoc,right_mul,actual_pair_trace,Matrix.trace_mul_comm D B]

theorem three_one_ordered {N M:ℕ}(A B C:Mat N)(D:Mat M):
    (L M A*L M B*L M C*R N D).trace=(A*B*C).trace*D.trace:=by
  rw [left_mul,left_mul,actual_pair_trace]

theorem three_one_traceless {N M:ℕ}(A B C:Mat N)(D:Mat M)(tr:D.trace=0):
    (L M A*L M B*L M C*R N D).trace=0:=by rw [three_one_ordered,tr,mul_zero]

/-- All six shuffles preserving the order within each colour
factor. Same-block matrices can be noncommuting; no replacement
by independent diagonal weights was made. -/
def mixedWords {N M:ℕ}(A C:Mat N)(B D:Mat M):Fin 6→End N M:=
    ![L M A*L M C*R N B*R N D,
      L M A*R N B*L M C*R N D,
      L M A*R N B*R N D*L M C,
      R N B*L M A*L M C*R N D,
      R N B*L M A*R N D*L M C,
      R N B*R N D*L M A*L M C]

theorem each_mixed_word {N M:ℕ}(A C:Mat N)(B D:Mat M)(i:Fin 6):
    mixedWords A C B D i=L M A*L M C*R N B*R N D:=by
  have h1: R N B*L M A=L M A*R N B:=(left_right_commute A B).eq.symm
  have h2: R N B*L M C=L M C*R N B:=(left_right_commute C B).eq.symm
  have h3: R N D*L M C=L M C*R N D:=(left_right_commute C D).eq.symm
  have h4: R N D*L M A=L M A*R N D:=(left_right_commute A D).eq.symm
  fin_cases i
  · rfl
  · norm_num [mixedWords]
    rw [mul_assoc (L M A) (R N B) (L M C),h2,←mul_assoc]
  · norm_num [mixedWords]
    rw [mul_assoc (L M A*R N B) (R N D) (L M C),h3,←mul_assoc,
      mul_assoc (L M A) (R N B) (L M C),h2,←mul_assoc]
  · norm_num [mixedWords];rw [h1,
      mul_assoc (L M A) (R N B) (L M C),h2,←mul_assoc]
  · norm_num [mixedWords];rw [h1,
      mul_assoc (L M A*R N B) (R N D) (L M C),h3,←mul_assoc,
      mul_assoc (L M A) (R N B) (L M C),h2,←mul_assoc]
  · norm_num [mixedWords];rw [mul_assoc (R N B) (R N D) (L M A),h4,←mul_assoc,h1,
      mul_assoc (L M A*R N B) (R N D) (L M C),h3,←mul_assoc,
      mul_assoc (L M A) (R N B) (L M C),h2,←mul_assoc]

theorem all_mixed_traces {N M:ℕ}(A C:Mat N)(B D:Mat M):
    (∑i:Fin 6,(mixedWords A C B D i).trace)=6*(A*C).trace*(B*D).trace:=by
  simp_rw [each_mixed_word,two_two_ordered]
  norm_num [Fin.sum_univ_six]
  ring

#print axioms actual_original_adj
#print axioms actual_pair_trace
#print axioms two_two_ordered
#print axioms three_one_traceless
#print axioms all_mixed_traces
end AdS5CFT4.Moduli.CoulombBlock.LoopColor
