import AdS5CFT4.Protected.L5OpenMatrixRecurrence
noncomputable section
namespace AdS5CFT4.Protected.L5Mixed
open Finset MvPolynomial Matrix
open AdS5CFT4.Protected.TraceSplit (mat tr derivative_trace)
open AdS5CFT4.Protected.FiniteColorFtermLiteral (Pol)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}
lemma trace0(N:ℕ):tr N 0=C (N:ℂ):=by simp [tr]
lemma inner_unit(N:ℕ):Gaussian.inner (1:Pol (Ix N)) 1=1:=by unfold Gaussian.inner;simp
lemma openNorm_zero(N:ℕ):openNorm N 0=N:=by
 have E(i j:Fin N):Gaussian.inner ((1:AMat N) i j) ((1:AMat N) i j)=if i=j then 1 else 0:=by
  by_cases h:i=j
  · simp [h,Matrix.one_apply,inner_unit]
  · simp [h,Matrix.one_apply,Gaussian.inner_coeff]
 unfold openNorm;simp only [pow_zero,E];simp
/-- Actual cyclic creation/annihilation dictionary: the extra marked line gives m+1. -/
theorem actual_trace_open_norm(N m:ℕ):Gaussian.inner (tr N (m+1)) (tr N (m+1))=((m+1:ℕ):ℂ)*openNorm N m:=by
 have E:tr N (m+1)=∑i:Fin N,∑j:Fin N,X (i,j)*(mat N^m) j i:=by
  rw [tr,pow_succ',Matrix.trace]
  simp only [Matrix.diag,Matrix.mul_apply];rfl
 conv_lhs=>arg 1;rw [E]
 simp_rw [inner_sum_left,actual_adjoint,derivative_trace]
 have K(i j:Fin N):(m+1)•((mat N^m) j i)=C ((m+1:ℕ):ℂ)*((mat N^m) j i):=by simp [nsmul_eq_mul]
 simp_rw [K,inner_scalarR,←mul_sum]
 rfl
lemma openNorm_one(N:ℕ):openNorm N 1=(N:ℂ)^2:=by
 change openNorm N (0+1)=(N:ℂ)^2
 rw [actual_open_recurrence N 0]
 simp only [Nat.zero_add,sum_range_one,Nat.zero_sub,trace0,inner_scalarR,←mul_sum]
 change (N:ℂ)*openNorm N 0=(N:ℂ)^2
 rw [openNorm_zero];ring
lemma traceNorm_one(N:ℕ):Gaussian.inner (tr N 1) (tr N 1)=N:=by
 rw [actual_trace_open_norm N 0,openNorm_zero];norm_num
lemma traceNorm_two(N:ℕ):Gaussian.inner (tr N 2) (tr N 2)=2*(N:ℂ)^2:=by
 rw [actual_trace_open_norm N 1,openNorm_one];norm_num
lemma openNorm_two(N:ℕ):openNorm N 2=(N:ℂ)^3+N:=by
 change openNorm N (1+1)=(N:ℂ)^3+N
 rw [actual_open_recurrence N 1]
 simp only [Nat.reduceAdd,sum_range_succ,sum_range_zero,sum_range_one,zero_add,add_zero,Nat.reduceSub,pow_zero,trace0,inner_scalarR,←mul_sum]
 rw [actual_diagonal_endpoint]
 change (N:ℂ)*openNorm N 1+Gaussian.inner (tr N 1) (tr N 1)=_
 rw [openNorm_one,traceNorm_one];ring
lemma center_power12_moment(N:ℕ):
 (∑j:Fin N,∑k:Fin N,Gaussian.inner ((mat N^2) k j) (tr N 1*(mat N^1) k j))=2*openNorm N 1:=by
 have K(k j:Fin N):AdS5CFT4.Protected.TraceSplit.centerDeriv ((mat N^2) k j)=C (2:ℂ)*((mat N^1) k j):=by
  rw [show (2:ℕ)=1+1 by rfl,actual_center_power]
  change (2:ℕ)•((mat N^1) k j)=_
  rw [nsmul_eq_mul]
  have E:((2:ℕ):Pol (Ix N))=C (2:ℂ):=by exact (map_natCast (C:ℂ→+*Pol (Ix N)) 2).symm
  rw [E]
 simp_rw [center_adjoint_reverse,K,inner_scalarL,map_ofNat,←mul_sum]
 rfl
lemma openNorm_three(N:ℕ):openNorm N 3=(N:ℂ)^4+5*(N:ℂ)^2:=by
 change openNorm N (2+1)=(N:ℂ)^4+5*(N:ℂ)^2
 rw [actual_open_recurrence N 2]
 simp only [Nat.reduceAdd,sum_range_succ,sum_range_zero,sum_range_one,zero_add,add_zero,Nat.reduceSub,pow_zero,trace0,inner_scalarR,←mul_sum]
 rw [actual_diagonal_endpoint,center_power12_moment]
 change (N:ℂ)*openNorm N 2+2*openNorm N 1+Gaussian.inner (tr N 2) (tr N 2)=_
 rw [openNorm_two,openNorm_one,traceNorm_two];ring
lemma traceNorm_three(N:ℕ):Gaussian.inner (tr N 3) (tr N 3)=3*(N:ℂ)^3+3*N:=by
 rw [actual_trace_open_norm N 2,openNorm_two];push_cast;ring
lemma traceNorm_four(N:ℕ):Gaussian.inner (tr N 4) (tr N 4)=4*(N:ℂ)^4+20*(N:ℂ)^2:=by
 rw [actual_trace_open_norm N 3,openNorm_three];push_cast;ring
#print axioms actual_trace_open_norm
#print axioms openNorm_three
#print axioms traceNorm_four
end AdS5CFT4.Protected.L5Mixed
