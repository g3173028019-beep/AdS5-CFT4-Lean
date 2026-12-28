import AdS5CFT4.Protected.L5OpenMatrixNorms
noncomputable section
namespace AdS5CFT4.Protected.L5Mixed
open Finset Matrix MvPolynomial
open AdS5CFT4.Protected.TraceSplit (mat tr centerDeriv center_first)
open AdS5CFT4.Protected.FiniteColorFtermLiteral (Pol)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_conj inner_sum_left inner_add_left)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate BigOperators
variable {N:ℕ}
lemma linear_reverse(e:Ix N)(P Q:Pol (Ix N)):Gaussian.inner P (X e*Q)=Gaussian.inner (pderiv e P) Q:=by rw [←inner_conj,actual_adjoint,inner_conj]
/-- Actual open divergence of a word: both cut ends are independently summed. -/
theorem actual_divergence(N m:ℕ): (∑j:Fin N,∑i:Fin N,pderiv (i,j) ((mat N^(m+1)) i j))=∑r∈range (m+1),tr N r*tr N (m-r):=by
 simp_rw [actual_power_entry,Finset.sum_comm (s:=univ) (t:=range (m+1))]
 apply sum_congr rfl;intro r _
 rw [sum_comm];simp only [tr,Matrix.trace,Matrix.diag,sum_mul,mul_sum]
lemma div_three(N:ℕ):(∑j:Fin N,∑i:Fin N,pderiv (i,j) ((mat N^3) i j))=C (2*(N:ℂ))*tr N 2+(tr N 1)^2:=by
 change (∑j:Fin N,∑i:Fin N,pderiv (i,j) ((mat N^(2+1)) i j))=_
 rw [actual_divergence]
 simp only [Nat.reduceAdd,sum_range_succ,sum_range_zero,sum_range_one,zero_add,add_zero,Nat.reduceSub,trace0,map_mul,map_ofNat]
 ring
lemma center3_entry(i j:Fin N):centerDeriv ((mat N^3) i j)=C (3:ℂ)*((mat N^2) i j):=by
 rw [show (3:ℕ)=2+1 by rfl,actual_center_power]
 change (3:ℕ)•((mat N^2) i j)=_
 rw [nsmul_eq_mul]
 have E:((3:ℕ):Pol (Ix N))=C (3:ℂ):=by exact (map_natCast (C:ℂ→+*Pol (Ix N)) 3).symm
 rw [E]
theorem moment_3_12(N:ℕ):(∑j:Fin N,∑i:Fin N,Gaussian.inner ((mat N^3) i j) (tr N 1*(mat N^2) i j))=3*((N:ℂ)^3+N):=by
 simp_rw [center_adjoint_reverse,center3_entry,inner_scalarL,map_ofNat,←mul_sum]
 change 3*openNorm N 2=_;rw [openNorm_two]
lemma moment_11_2(N:ℕ):Gaussian.inner ((tr N 1)^2) (tr N 2)=2*(N:ℂ):=by
 rw [pow_two,center_adjoint_actual,show (2:ℕ)=1+1 by rfl,center_first]
 change Gaussian.inner (tr N 1) ((2:ℕ)•tr N 1)=_
 have E:((2:ℕ):Pol (Ix N))=C (2:ℂ):=by exact (map_natCast (C:ℂ→+*Pol (Ix N)) 2).symm
 rw [nsmul_eq_mul,E,inner_scalarR,traceNorm_one]
theorem moment_3_21(N:ℕ):(∑j:Fin N,∑i:Fin N,Gaussian.inner ((mat N^3) i j) (tr N 2*(mat N) i j))=4*(N:ℂ)^3+2*N:=by
 have E(i j:Fin N):tr N 2*(mat N) i j=X (i,j)*tr N 2:=by rw [mul_comm];rfl
 simp_rw [E,linear_reverse,←inner_sum_left]
 rw [div_three,inner_add_left,inner_scalarL,traceNorm_two,moment_11_2]
 simp;ring
theorem moment_3trace_12(N:ℕ):Gaussian.inner (tr N 3) (tr N 1*tr N 2)=6*(N:ℂ)^2:=by
 rw [center_adjoint_reverse,show (3:ℕ)=2+1 by rfl,center_first]
 change Gaussian.inner ((3:ℕ)•tr N 2) (tr N 2)=_
 have E:((3:ℕ):Pol (Ix N))=C (3:ℂ):=by exact (map_natCast (C:ℂ→+*Pol (Ix N)) 3).symm
 rw [nsmul_eq_mul,E,inner_scalarL,traceNorm_two]
 simp;ring
#print axioms actual_divergence
#print axioms moment_3_21
#print axioms moment_3trace_12
end AdS5CFT4.Protected.L5Mixed
