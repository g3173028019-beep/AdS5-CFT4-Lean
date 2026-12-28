import AdS5CFT4.Protected.GiantDeterminantPairNorm
import AdS5CFT4.Perturbative.OneLoopPositive
/-! The actual X center trace decouples from the original
finite-rank vertex even in a heavy determinant product.
The Z determinant remains uncentered throughout. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Finset Matrix MvPolynomial
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical
def lin(N:ℕ):P N:=obs [false]
def centerState(N:ℕ):P N:=giant N*lin N*lin N

lemma lin_grad_false(N:ℕ):grad false (lin N)=1:=by
 rw [lin,grad_obs];simp [cuts,word]
lemma lin_grad_true(N:ℕ):grad true (lin N)=0:=by
 rw [lin,grad_obs];simp [cuts]
lemma lin_zero(N:ℕ):oneLoop (lin N)=0:=by
 rw [lin,oneLoop_channels];simp [channel,cuts]

theorem center_protected(N:ℕ):oneLoop (centerState N)=0:=by
 rw [centerState,oneLoop_product,show oneLoop (giant N*lin N)=0 from linear_trace_no_join N,
    lin_zero,lin_grad_false,lin_grad_true]
 simp [Perturbative.comm]

lemma lin_diff(N:ℕ)(i j:Fin N):
 pderiv (false,i,j) (lin N)=if i=j then 1 else 0:=by
 have H:=congrArg (fun A:Matrix (Fin N) (Fin N) (P N)=>A j i) (lin_grad_false N)
 change pderiv (false,i,j) (lin N)=(1:Matrix (Fin N) (Fin N) (P N)) j i at H
 simpa [Matrix.one_apply,eq_comm] using H

lemma second_center(N:ℕ)(i j:Fin N):
 pderiv (false,j,i) (pderiv (false,i,j) (centerState N))=
 if i=j then giant N+giant N else 0:=by
 have H:pderiv (false,i,j) (giant N)=0:=false_part N j i
 have K:pderiv (false,j,i) (giant N)=0:=false_part N i j
 by_cases E:i=j
 · subst j
   simp [centerState,pderiv_mul,H,lin_diff]
 · rw [centerState]
   simp [pderiv_mul,H,lin_diff,E,Ne.symm E,K]

lemma center_diag(N:ℕ)(i j:Fin N):
 pderiv (false,j,j) (pderiv (false,i,i) (centerState N))=giant N+giant N:=by
 have H:pderiv (false,i,i) (giant N)=0:=false_part N i i
 have K:pderiv (false,j,j) (giant N)=0:=false_part N j j
 simp [centerState,pderiv_mul,H,K,lin_diff]

lemma center_expansion(N:ℕ):centerState N=∑i:Fin N,∑j:Fin N,X (false,i,i)*(X (false,j,j)*giant N):=by
 simp only [centerState,lin,obs,word,mul_one,Matrix.trace,Matrix.diag_apply,letter,
   Finset.mul_sum,Finset.sum_mul]
 apply sum_congr rfl
 intro i _
 apply sum_congr rfl
 intro j _
 ring

theorem pair_center_gram(N:ℕ):
 Gaussian.inner (pairState N) (centerState N)=2*(N:ℂ)*(N.factorial:ℂ):=by
 rw [actual_pair_expansion]
 simp only [inner_sum_left,actual_adjoint,second_center]
 have H(i j:Fin N):Gaussian.inner (giant N) (if i=j then giant N+giant N else 0)=
    if i=j then 2*(N.factorial:ℂ) else 0:=by
   split_ifs
   · rw [BargmannTransport.inner_add_right,actual_det_norm,two_mul]
   · simp [Gaussian.inner_coeff]
 simp_rw [H]
 simp
 ring

theorem center_norm(N:ℕ):
 Gaussian.inner (centerState N) (centerState N)=2*(N:ℂ)^2*(N.factorial:ℂ):=by
 nth_rw 1 [center_expansion]
 simp only [inner_sum_left,actual_adjoint,center_diag,BargmannTransport.inner_add_right,actual_det_norm]
 simp
 ring

#print axioms center_protected
#print axioms pair_center_gram
#print axioms center_norm
end AdS5CFT4.Protected.GiantLoop
