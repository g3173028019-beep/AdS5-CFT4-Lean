import AdS5CFT4.Protected.L5DiagonalPacketGram
import AdS5CFT4.Protected.QuadraticTraceSplit
noncomputable section
namespace AdS5CFT4.Protected.L5Mixed
open Finset MvPolynomial Matrix
open AdS5CFT4.Protected.TraceSplit (mat tr dx dx_pow centerDeriv)
open AdS5CFT4.Protected.FiniteColorFtermLiteral (Pol)
open AdS5CFT4.Perturbative (sandwich_entry)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}
lemma actual_power_entry(m:ℕ)(i j a b:Fin N):
 pderiv (i,j) ((mat N^(m+1)) a b)=∑r∈range (m+1),(mat N^r) a i*(mat N^(m-r)) j b:=by
 change dx i j (mat N^(m+1)) a b=_
 rw [dx_pow,Matrix.sum_apply]
 simp only [Nat.add_one_sub_one,sandwich_entry]
lemma actual_center_power(m:ℕ)(a b:Fin N):centerDeriv ((mat N^(m+1)) a b)=(m+1)•(mat N^m) a b:=by
 unfold centerDeriv
 simp_rw [actual_power_entry]
 rw [sum_comm]
 have E(r:ℕ)(hr:r∈range (m+1)):(∑i:Fin N,(mat N^r) a i*(mat N^(m-r)) i b)=(mat N^m) a b:=by
  have K:r+(m-r)=m:=by have hk:=mem_range.mp hr;omega
  rw [←Matrix.mul_apply,←pow_add,K]
 rw [sum_congr rfl E];simp
def openNorm(N m:ℕ):ℂ:=∑j:Fin N,∑i:Fin N,Gaussian.inner ((mat N^m) i j) ((mat N^m) i j)
lemma actual_open_adj(m:ℕ)(i j:Fin N):
 Gaussian.inner ((mat N^(m+1)) i j) ((mat N^(m+1)) i j)=
 ∑k:Fin N,Gaussian.inner ((mat N^m) k j) (pderiv (i,k) ((mat N^(m+1)) i j)):=by
 have E:(mat N^(m+1)) i j=∑k:Fin N,X (i,k)*(mat N^m) k j:=by rw [pow_succ',Matrix.mul_apply];rfl
 conv_lhs=>arg 1;rw [E]
 rw [inner_sum_left];simp_rw [actual_adjoint]
/-- Every original matrix-entry derivative and every detached color loop measured. -/
theorem actual_open_recurrence(N m:ℕ):openNorm N (m+1)=
 ∑r∈range (m+1),∑j:Fin N,∑k:Fin N,Gaussian.inner ((mat N^m) k j) (tr N r*(mat N^(m-r)) k j):=by
 unfold openNorm
 simp_rw [actual_open_adj,actual_power_entry,inner_sum_right]
 simp_rw [Finset.sum_comm (s:=(univ:Finset (Fin N))) (t:=range (m+1))]
 apply sum_congr rfl;intro r _;apply sum_congr rfl;intro j _
 rw [Finset.sum_comm]
 apply sum_congr rfl;intro k _
 rw [←inner_sum_right,←sum_mul];rfl
lemma actual_diagonal_endpoint(A:AMat N)(q:Pol (Ix N)):
 (∑j:Fin N,∑i:Fin N,Gaussian.inner (A i j) (q*(1:AMat N) i j))=Gaussian.inner A.trace q:=by
 have E(i j:Fin N):Gaussian.inner (A i j) (q*(1:AMat N) i j)=if i=j then Gaussian.inner (A i j) q else 0:=by
  by_cases h:i=j
  · simp [Matrix.one_apply,h]
  · simp [Matrix.one_apply,h,Gaussian.inner_coeff]
 simp_rw [E]
 have K(j:Fin N):(∑i:Fin N,if i=j then Gaussian.inner (A i j) q else 0)=Gaussian.inner (A j j) q:=by simp
 simp_rw [K];rw [←inner_sum_left];rfl
lemma center_adjoint_actual(P Q:Pol (Ix N)):Gaussian.inner (tr N 1*P) Q=Gaussian.inner P (centerDeriv Q):=by
 have T:tr N 1=∑i:Fin N,X (i,i):=by simp [tr,mat,Matrix.trace,Matrix.diag]
 rw [T,sum_mul,inner_sum_left,centerDeriv,inner_sum_right]
 apply sum_congr rfl;intro i _;exact actual_adjoint _ _ _
lemma center_adjoint_reverse(P Q:Pol (Ix N)):Gaussian.inner P (tr N 1*Q)=Gaussian.inner (centerDeriv P) Q:=by
 rw [←inner_conj,center_adjoint_actual,inner_conj]
#print axioms actual_power_entry
#print axioms actual_open_recurrence
#print axioms actual_diagonal_endpoint
end AdS5CFT4.Protected.L5Mixed
