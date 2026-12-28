import AdS5CFT4.SUSY.MultiSymPolynomial
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Literal finite-color trace dictionary for the commuting
diagonal scalar ring. Three diagonal field matrices over the
actual polynomial ring realize the polarized power sums.
A two-insertion product resolves exactly into distinct-color
and collision traces, for every finite N. This is a selected
true multiplication identity, not a full presentation of
relations among all interacting noncommutative traces. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.MultiSym

def colorMatrix(N:ℕ)(j:Fin 3):Matrix (Fin N) (Fin N) (Poly N):=
 Matrix.diagonal (fun i=>X (i,j))
def rowMono{N:ℕ}(a:Grade)(i:Fin N):Poly N:=
 X (i,0)^(a 0)*X (i,1)^(a 1)*X (i,2)^(a 2)
def moment(N:ℕ)(a:Grade):Poly N:=∑i:Fin N,rowMono a i
theorem trace_moment(N:ℕ)(a:Grade):
 Matrix.trace ((colorMatrix N 0)^a 0*(colorMatrix N 1)^a 1*(colorMatrix N 2)^a 2)=moment N a:=by
 classical
 unfold colorMatrix moment rowMono
 simp [Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Pi.pow_apply]
lemma rowMono_mul{N:ℕ}(a b:Grade)(i:Fin N):rowMono a i*rowMono b i=rowMono (a+b) i:=by
 unfold rowMono
 simp only [Pi.add_apply,pow_add]
 ring
def distinctTwo(N:ℕ)(a b:Grade):Poly N:=
 ∑i:Fin N,∑j:Fin N,if i=j then 0 else rowMono a i*rowMono b j
theorem full_two_insertion(N:ℕ)(a b:Grade):
 moment N a*moment N b=moment N (a+b)+distinctTwo N a b:=by
 classical
 unfold moment distinctTwo
 rw [Finset.sum_mul]
 simp_rw [Finset.mul_sum]
 rw [←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro i hi
 have H:(∑j:Fin N,if i=j then rowMono (a+b) i else 0)=rowMono (a+b) i:=by simp
 rw [←H,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro j hj
 by_cases h:i=j
 · subst j;rw [rowMono_mul];simp
 · simp [h,Ne.symm h]
theorem rank_one_collapse(a b:Grade):moment 1 a*moment 1 b=moment 1 (a+b):=by rw [full_two_insertion];simp [distinctTwo]
theorem symmetric_two(N:ℕ)(a b:Grade):distinctTwo N a b=distinctTwo N b a:=by
 have H:=full_two_insertion N a b
 have J:=full_two_insertion N b a
 rw [mul_comm,add_comm b a] at J
 exact add_left_cancel (H.symm.trans J)
#print axioms trace_moment
#print axioms full_two_insertion
#print axioms rank_one_collapse
end AdS5CFT4.SUSY.MultiSym
