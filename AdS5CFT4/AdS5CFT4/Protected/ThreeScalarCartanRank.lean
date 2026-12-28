import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Degree-(2,2,2) holomorphic Gram determinant of three
complex scalars on the actual traceless commuting Cartan
slice. It is the determinant of the three-by-three matrix
of literal trace pairings, not a positive Hermitian norm.
The rank threshold comes from the center-zero constraint. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Matrix Finset
abbrev Chart(N:ℕ):=Fin 3→Fin N→ℂ
def gram(N:ℕ)(x:Chart N):Matrix (Fin 3) (Fin 3) ℂ:=fun i j=>∑a:Fin N,x i a*x j a
def detGram(N:ℕ)(x:Chart N):ℂ:=(gram N x).det
def traceless{N:ℕ}(x:Chart N):Prop:=∀i:Fin 3,∑j:Fin N,x i j=0

def diagonal{N:ℕ}(x:Chart N)(i:Fin 3):Matrix (Fin N) (Fin N) ℂ:=Matrix.diagonal (x i)
theorem actual_diagonal_pair(N:ℕ)(x:Chart N)(i j:Fin 3):
 (diagonal x i*diagonal x j).trace=gram N x i j:=by
 unfold diagonal gram
 simp [Matrix.trace,Matrix.diagonal_mul,Matrix.diag]

theorem actual_traceless_diagonal{N:ℕ}(x:Chart N)(h:traceless x)(i:Fin 3):
 (diagonal x i).trace=0:=by simpa [diagonal,Matrix.trace_diagonal] using h i

theorem rank1_zero(x:Chart 1)(h:traceless x):detGram 1 x=0:=by
 have H(i:Fin 3):x i 0=0:=by simpa [traceless,Fin.sum_univ_one] using h i
 rw [detGram,Matrix.det_fin_three]
 norm_num [gram,Fin.sum_univ_one,H]

theorem rank2_zero(x:Chart 2)(h:traceless x):detGram 2 x=0:=by
 have H(i:Fin 3):x i 1= -x i 0:=by
   have E:=h i
   rw [Fin.sum_univ_two] at E
   linear_combination E
 rw [detGram,Matrix.det_fin_three]
 simp [gram,Fin.sum_univ_two,H]
 ring

theorem rank3_zero(x:Chart 3)(h:traceless x):detGram 3 x=0:=by
 have H(i:Fin 3):x i 2= -x i 0-x i 1:=by
   have E:=h i
   rw [Fin.sum_univ_three] at E
   linear_combination E
 rw [detGram,Matrix.det_fin_three]
 simp [gram,Fin.sum_univ_three,H]
 ring

theorem no_commuting_degree_six{N:ℕ}(hN:N≤3)(x:Chart N)(h:traceless x):detGram N x=0:=by
 interval_cases N
 · rw [detGram,Matrix.det_fin_three]
   simp [gram]
 · exact rank1_zero x h
 · exact rank2_zero x h
 · exact rank3_zero x h

#print axioms actual_diagonal_pair
#print axioms no_commuting_degree_six
end AdS5CFT4.Protected.ThreeScalarGram
