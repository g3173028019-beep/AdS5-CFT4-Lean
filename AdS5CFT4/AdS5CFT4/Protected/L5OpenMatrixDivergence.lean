import AdS5CFT4.Protected.L5OpenMatrixNorms
noncomputable section
namespace AdS5CFT4.Protected.L5Mixed
open Finset Matrix MvPolynomial
open AdS5CFT4.Protected.TraceSplit (mat tr)
open AdS5CFT4.Protected.FiniteColorFtermLiteral (Pol)
open scoped Classical BigOperators
/-- Actual finite two cut-end sums in the open word. -/
theorem actual_divergence_core(N m:ℕ): (∑j:Fin N,∑i:Fin N,pderiv (i,j) ((mat N^(m+1)) i j))=∑r∈range (m+1),tr N r*tr N (m-r):=by
 calc
  _=∑j:Fin N,∑i:Fin N,∑r∈range (m+1),(mat N^r) i i*(mat N^(m-r)) j j:=by simp only [actual_power_entry]
  _=∑j:Fin N,∑r∈range (m+1),∑i:Fin N,(mat N^r) i i*(mat N^(m-r)) j j:=by
   apply sum_congr rfl;intro j _;rw [sum_comm]
  _=∑r∈range (m+1),∑j:Fin N,∑i:Fin N,(mat N^r) i i*(mat N^(m-r)) j j:=sum_comm
  _=_:=by
   apply sum_congr rfl;intro r _
   simp only [tr,Matrix.trace,Matrix.diag,sum_mul,mul_sum]
   rw [sum_comm]
lemma div_three_core(N:ℕ):(∑j:Fin N,∑i:Fin N,pderiv (i,j) ((mat N^3) i j))=C (2*(N:ℂ))*tr N 2+(tr N 1)^2:=by
 change (∑j:Fin N,∑i:Fin N,pderiv (i,j) ((mat N^(2+1)) i j))=_
 rw [actual_divergence_core]
 simp only [Nat.reduceAdd,sum_range_succ,sum_range_zero,sum_range_one,zero_add,add_zero,Nat.reduceSub,trace0,map_mul,map_ofNat]
 ring
#print axioms actual_divergence_core
#print axioms div_three_core
end AdS5CFT4.Protected.L5Mixed
