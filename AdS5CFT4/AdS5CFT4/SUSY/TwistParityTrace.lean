import AdS5CFT4.SUSY.SchurAdS5Gamma
import Mathlib.LinearAlgebra.Matrix.Kronecker
/-! Literal one-loop parity-odd spin and color numerator for a
massive 3d Dirac adjoint fermion. All three Pauli directions and
finite N color trace are actual matrices, not a predeclared
Dynkin-index constant. A physical determinant sign and the
regularization of the total KK tower are separate. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.ParityLoop
abbrev V:=Fin 3→ℂ
abbrev M2:=Bispinor
def σ:=SchurKK.sig
def eps(i j k:Fin 3):ℂ:=
 if (i=0∧j=1∧k=2)∨(i=1∧j=2∧k=0)∨(i=2∧j=0∧k=1) then 1
 else if (i=0∧j=2∧k=1)∨(i=2∧j=1∧k=0)∨(i=1∧j=0∧k=2) then -1 else 0
theorem triple(i j k:Fin 3):
 trace (σ i*σ j*σ k)=2*Complex.I*eps i j k:=by
 fin_cases i<;>fin_cases j<;>fin_cases k<;>
 norm_num [σ,SchurKK.sig,pauli,eps,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I] <;>ring
lemma eps_swap(i j k:Fin 3):eps i k j= -eps i j k:=by fin_cases i<;>fin_cases j<;>fin_cases k<;>norm_num [eps]
def slash(p:V):M2:=∑i,p i • σ i
def P(m:ℂ)(p:V):M2:=(-Complex.I) • slash p+m • (1:M2)
def numerator(i j:Fin 3)(k p:V)(m:ℂ):ℂ:=trace (σ i*P m k*σ j*P m (k+p))
def odd(i j:Fin 3)(k p:V)(m:ℂ):ℂ:=(numerator i j k p m-numerator i j k p (-m))/2
lemma cross_terms(i j:Fin 3)(k p:V)(m:ℂ):
 odd i j k p m=(-Complex.I*m)*(trace (σ i*slash k*σ j)+trace (σ i*σ j*slash (k+p))):=by
 unfold odd numerator P
 simp only [Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,mul_one,one_mul,
  Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
 ring
lemma triple_left(i j:Fin 3)(p:V):
 trace (σ i*slash p*σ j)=∑k,(p k)*(2*Complex.I*eps i k j):=by
 unfold slash
 simp_rw [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,triple]
lemma triple_right(i j:Fin 3)(p:V):
 trace (σ i*σ j*slash p)=∑k,(p k)*(2*Complex.I*eps i j k):=by
 unfold slash
 simp_rw [Finset.mul_sum,mul_smul_comm,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,triple]
theorem odd_actual(i j:Fin 3)(k p:V)(m:ℂ):
 odd i j k p m=2*m*∑l,p l*eps i j l:=by
 rw [cross_terms,triple_left,triple_right,←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro l hl
 rw [eps_swap i j l]
 simp only [Pi.add_apply,←mul_assoc]
 ring_nf
 rw [pow_two Complex.I,Complex.I_mul_I] <;>ring
abbrev Color(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
abbrev Adj(N:ℕ):=Matrix (Fin N×Fin N) (Fin N×Fin N) ℂ
def adMat{N:ℕ}(A:Color N):Adj N:=A ⊗ₖ (1:Color N)-(1:Color N) ⊗ₖ A.transpose
def flatten{N:ℕ}(A:Color N):(Fin N×Fin N)→ℂ:=fun ij=>A ij.1 ij.2
theorem ad_action{N:ℕ}(A B:Color N):
 adMat A *ᵥ flatten B=flatten (A*B-B*A):=by
 ext p;rcases p with ⟨i,j⟩
 rw [adMat,Matrix.sub_mulVec]
 simp [flatten,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,Matrix.mul_apply,
    mul_ite,ite_mul,mul_assoc,Finset.sum_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro k hk;exact mul_comm _ _
theorem adjoint_trace{N:ℕ}(A B:Color N):
 trace (adMat A*adMat B)=2*(N:ℂ)*trace (A*B)-2*trace A*trace B:=by
 unfold adMat
 rw [sub_mul,mul_sub,mul_sub]
 simp only [←Matrix.mul_kronecker_mul,one_mul,mul_one,Matrix.trace_sub,Matrix.trace_kronecker,
   Matrix.trace_one,Matrix.trace_transpose,←Matrix.transpose_mul,Matrix.trace_mul_comm A.transpose B.transpose,
   Fintype.card_fin]
 rw [Matrix.trace_mul_comm B A]
 ring
theorem adjoint_index{N:ℕ}(A B:Color N)(hA:trace A=0)(hB:trace B=0):
 trace (adMat A*adMat B)=2*(N:ℂ)*trace (A*B):=by
 rw [adjoint_trace,hA,hB];ring
#print axioms triple
#print axioms odd_actual
#print axioms ad_action
#print axioms adjoint_index
end AdS5CFT4.SUSY.ParityLoop
