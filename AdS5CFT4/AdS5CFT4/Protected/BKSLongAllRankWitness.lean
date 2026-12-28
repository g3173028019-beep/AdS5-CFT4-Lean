import AdS5CFT4.Protected.BKSLongD4Rows
import AdS5CFT4.Protected.L5BKSHeavyWitness
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
def ncTwoX(p q:Fin N):Mat N ℂ:=E (p,p)-E (q,q)
def ncTwoY(p q:Fin N):Mat N ℂ:=E (p,q)+E (q,p)
def ncTwoJ(p q:Fin N):Mat N ℂ:=E (p,q)-E (q,p)
def ncTwoP(p q:Fin N):Mat N ℂ:=E (p,p)+E (q,q)
lemma ncTwoX_trace(p q:Fin N):trace (ncTwoX p q)=0:=by simp [ncTwoX,Matrix.trace_sub,nc_unit_trace]
lemma ncTwoY_trace(p q:Fin N)(h:p≠q):trace (ncTwoY p q)=0:=by simp [ncTwoY,Matrix.trace_add,nc_unit_trace,h,Ne.symm h]
lemma ncTwoP_trace(p q:Fin N):trace (ncTwoP p q)=2:=by simp [ncTwoP,Matrix.trace_add,nc_unit_trace] <;> norm_num
lemma ncTwoXX(p q:Fin N)(h:p≠q):ncTwoX p q*ncTwoX p q=ncTwoP p q:=by
 simp [ncTwoX,ncTwoP,E,sub_mul,mul_sub,h,Ne.symm h]
lemma ncTwoC(p q:Fin N)(h:p≠q):br (ncTwoX p q) (ncTwoY p q)=(2:ℂ)•ncTwoJ p q:=by
 simp [ncTwoX,ncTwoY,ncTwoJ,br,E,sub_mul,mul_sub,add_mul,mul_add,h,Ne.symm h,two_smul] <;>abel
lemma ncTwoJJ(p q:Fin N)(h:p≠q):ncTwoJ p q*ncTwoJ p q= -ncTwoP p q:=by
 simp [ncTwoJ,ncTwoP,E,sub_mul,mul_sub,h,Ne.symm h] <;>abel
def ncTwoLetter(p q:Fin N)(a:Fin 2):Mat N ℂ:=if a=0 then ncTwoX p q else ncTwoY p q
def ncTwoCoord(p q:Fin N):Coord 2 N→ℂ:=fun z=>ncTwoLetter p q z.1 z.2.1 z.2.2
lemma ncTwo_raw(p q:Fin N)(a:Fin 2):(eval (ncTwoCoord p q)).mapMatrix (Z a)=ncTwoLetter p q a:=by
 apply Matrix.ext;intro i j;change eval (ncTwoCoord p q) (X (a,i,j))=_;rw [eval_X];rfl
lemma ncTwo_center(p q:Fin N)(h:p≠q)(a:Fin 2):(eval (ncTwoCoord p q)).mapMatrix (S a)=ncTwoLetter p q a:=by
 have T:eval (ncTwoCoord p q) (trace (Z (N:=N) a))=0:=by
   rw [map_trace_ring,ncTwo_raw];fin_cases a
   · exact ncTwoX_trace p q
   · exact ncTwoY_trace p q h
 apply Matrix.ext;intro i j
 change eval (ncTwoCoord p q) ((S a) i j)=_
 by_cases k:i=j <;>simp [S,Z,ic,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,k,T,ncTwoCoord,smul_eq_mul]
theorem ncTwo_eval_U(p q:Fin N)(h:p≠q):eval (ncTwoCoord p q) (ncA N*ncK N)= -16:=by
 rw [map_mul]
 have A:eval (ncTwoCoord p q) (ncA N)=2:=by
   rw [ncA,invCoord,Matrix.cons_val_zero,map_trace_ring,map_mul,ncTwo_center _ _ h]
   change trace (ncTwoX p q*ncTwoX p q)=2
   rw [ncTwoXX _ _ h,ncTwoP_trace]
 have K:eval (ncTwoCoord p q) (ncK N)= -8:=by
   rw [ncK,map_trace_ring,map_mul,show (eval (ncTwoCoord p q)).mapMatrix (ncC N)=br (ncTwoX p q) (ncTwoY p q) by simp only [ncC,ncX,ncY,br,map_mul,map_sub,ncTwo_raw];rfl,ncTwoC _ _ h,smul_mul_assoc,mul_smul_comm,smul_smul,ncTwoJJ _ _ h,Matrix.trace_smul,Matrix.trace_neg,ncTwoP_trace,smul_eq_mul]
   norm_num
 rw [A,K];norm_num
theorem actual_ncU_nonzero(hN:2≤N):ncA N*ncK N≠0:=by
 let p:Fin N:=⟨0,by omega⟩;let q:Fin N:=⟨1,by omega⟩
 have h:p≠q:=by intro H;have T:=congrArg Fin.val H;norm_num [p,q] at T
 intro H;have T:=ncTwo_eval_U p q h;rw [H,map_zero] at T;norm_num at T
#print axioms ncTwo_eval_U
#print axioms actual_ncU_nonzero
end AdS5CFT4.Protected.TwoLoopBPS
