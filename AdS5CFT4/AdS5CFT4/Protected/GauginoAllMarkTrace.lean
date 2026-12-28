import AdS5CFT4.Protected.GauginoAllMarkHessian
import Mathlib.LinearAlgebra.Matrix.Trace
noncomputable section
namespace AdS5CFT4.Protected.GauginoAllMark
open Matrix MvPolynomial Finset
open scoped Classical
variable {d N:ℕ}
abbrev M (d N:ℕ):=Matrix (Fin N) (Fin N) (B d)
def basisM(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(a:Fin d):M d N:=fun i j=>C (T a i j)
def gen(T:Fin d→Matrix (Fin N) (Fin N) ℂ):M d N:=fun i j=>∑ a:Fin d,C (T a i j)*X a
def dM(a:Fin d)(A:M d N):M d N:=fun i j=>pderiv a (A i j)
lemma actual_dM_mul(a:Fin d)(A D:M d N):dM a (A*D)=dM a A*D+A*dM a D:=by
 ext i j;simp only [dM,Matrix.mul_apply,map_sum,pderiv_mul,sum_add_distrib,Matrix.add_apply]
lemma actual_dM_gen(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(a:Fin d):dM a (gen T)=basisM T a:=by
 ext i j;simp [dM,gen,basisM,pderiv_C_mul,pderiv_X,Pi.single_apply]
lemma actual_dM_basis(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(a b:Fin d):dM a (basisM T b)=0:=by ext i j;simp [dM,basisM]
lemma actual_dM_pow(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(a:Fin d)(k:ℕ):
 dM a ((gen T)^k)=∑ r∈range k,(gen T)^r*basisM T a*(gen T)^(k-1-r):=by
 induction k with
 | zero=>ext i j;by_cases H:i=j <;>simp [dM,Matrix.one_apply,H]
 | succ k ih=>
   rw [pow_succ,actual_dM_mul,actual_dM_gen,ih,sum_mul,sum_range_succ]
   simp only [Nat.add_one_sub_one,Nat.sub_self,pow_zero,mul_one]
   apply congrArg (·+_);apply sum_congr rfl;intro r H
   rw [show k-r=k-1-r+1 by have:=mem_range.mp H;omega,pow_succ,Matrix.mul_assoc]
lemma traceD(a:Fin d)(A:M d N):pderiv a A.trace=(dM a A).trace:=by simp [Matrix.trace,Matrix.diag,dM,map_sum]
lemma actual_trace_grad(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(a:Fin d)(k:ℕ):
 pderiv a ((gen T)^(k+1)).trace=(k+1)•(basisM T a*(gen T)^k).trace:=by
 rw [traceD,actual_dM_pow,Matrix.trace_sum]
 simp only [Nat.add_one_sub_one]
 rw [sum_congr rfl (g:=fun _=>(basisM T a*(gen T)^k).trace) (by
   intro r hr
   rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,←pow_add,Nat.sub_add_cancel (by have:=mem_range.mp hr;omega)])]
 simp
def word(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(n:ℕ)(a b:Fin d):B d:=∑ r∈range (n+1),(basisM T a*(gen T)^r*basisM T b*(gen T)^(n-r)).trace
theorem actual_trace_hess(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(n:ℕ)(a b:Fin d):
 pderiv b (pderiv a ((gen T)^(n+2)).trace)=(n+2)•word T n a b:=by
 rw [show n+2=(n+1)+1 by omega,actual_trace_grad,map_nsmul]
 apply congrArg ((n+2)•·)
 rw [traceD,actual_dM_mul,actual_dM_basis,zero_mul,zero_add,actual_dM_pow,Matrix.mul_sum,Matrix.trace_sum]
 unfold word;simp only [Nat.add_one_sub_one,Matrix.mul_assoc]

theorem actual_marked_trace(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(n:ℕ)(a b:Fin d):marked (n+2) ((gen T)^(n+2)).trace a b=word T n a b:=by
 unfold marked;rw [actual_trace_hess,nsmul_eq_mul,show ((n+2:ℕ):B d)=C ((n+2:ℕ):ℂ) by exact (map_natCast C (n+2)).symm,←mul_assoc,←map_mul,inv_mul_cancel₀ (by positivity),map_one,one_mul]
lemma actual_trace_hom(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(k:ℕ):((gen T)^k).trace.IsHomogeneous k:=by
 have L(i j:Fin N):(gen T i j).IsHomogeneous 1:=by unfold gen;exact IsHomogeneous.sum _ _ _ (fun a _=>isHomogeneous_C_mul_X _ _)
 have H(n:ℕ):∀i j:Fin N,(((gen T)^n) i j).IsHomogeneous n:=by
   induction n with
   | zero=>intro i j;rw [pow_zero];by_cases E:i=j <;>simp [Matrix.one_apply,E,isHomogeneous_one,isHomogeneous_zero]
   | succ n ih=>intro i j;rw [pow_succ,Matrix.mul_apply];exact IsHomogeneous.sum _ _ _ (fun k _=>(ih i k).mul (L k j))
 exact IsHomogeneous.sum _ _ _ (fun i _=>H k i i)
def wordGram(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(n:ℕ):ℂ:=∑ a:Fin d,∑ b:Fin d,∑ c:Fin d,∑ e:Fin d,Gaussian.inner (word T n a b) (word T n c e)*braRead a b c e
theorem actual_raw_norm(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(n:ℕ):wordGram T n=((n:ℂ)+1)/(n+2)*Gaussian.inner ((gen T)^(n+2)).trace ((gen T)^(n+2)).trace:=by
 have H:=actual_measured_pair ((gen T)^(n+2)).trace ((gen T)^(n+2)).trace (actual_trace_hom T (n+2)) (by omega:0<n+2)
 unfold measured at H
 simp_rw [actual_marked_trace] at H
 unfold wordGram
 push_cast at H;convert H using 1 <;>ring
theorem actual_SU_cubic(T:Fin d→Matrix (Fin N) (Fin N) ℂ)(hN:0<N)
 (H:Gaussian.inner ((gen T)^3).trace ((gen T)^3).trace=3*((N:ℂ)^2-1)*((N:ℂ)^2-4)/N):
 wordGram T 1=2*((N:ℂ)^2-1)*((N:ℂ)^2-4)/N:=by
 rw [actual_raw_norm T 1]
 norm_num only [Nat.cast_one,show (1:ℂ)+1=2 by norm_num,show (1:ℂ)+2=3 by norm_num,show 1+2=3 by norm_num]
 rw [H];ring
#print axioms actual_trace_hess
#print axioms actual_marked_trace
#print axioms actual_raw_norm
#print axioms actual_SU_cubic
end AdS5CFT4.Protected.GauginoAllMark
