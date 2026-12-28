import AdS5CFT4.Protected.GiantDeterminantJoin
import AdS5CFT4.Protected.GiantDoubleCofactorGram
import AdS5CFT4.Perturbative.BargmannTransport
/-! Actual determinant times quadratic independent-flavor
trace norm. All differentiations are of the original joint
Gaussian polynomial rather than a fitted Fock tensor product. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Finset Matrix MvPolynomial
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical
theorem actual_det_norm(N:ℕ):
 Gaussian.inner (giant N) (giant N)=(N.factorial:ℂ):=by
 rw [←original_tag_det,gaussian_rename_isometry,←GiantCofactor.full_minor_eq,Exterior.minor_inner]
 simp

lemma actual_first_X(N:ℕ)(i j:Fin N):
 pderiv (false,i,j) (pairState N)=(Xmat N j i+Xmat N j i)*giant N:=by
 have E:=congrArg (fun A:Matrix (Fin N) (Fin N) (P N)=>A j i) (pair_grad_X N)
 change pderiv (false,i,j) (pairTrace N)=Xmat N j i+Xmat N j i at E
 have H: pderiv (false,i,j) (giant N)=0:=false_part N j i
 rw [pairState,pderiv_mul,H,E]
 ring

lemma actual_second_X(N:ℕ)(i j:Fin N):
 pderiv (false,j,i) (pderiv (false,i,j) (pairState N))=giant N+giant N:=by
 rw [actual_first_X,pderiv_mul]
 have H:pderiv (false,j,i) (giant N)=0:=false_part N i j
 simp [Xmat,letter,H,pderiv_X_self,add_mul]

lemma actual_pair_expansion(N:ℕ):
 pairState N=∑i:Fin N,∑j:Fin N,X (false,i,j)*(X (false,j,i)*giant N):=by
 rw [pairState,pair_trace]
 unfold Matrix.trace
 simp only [Matrix.diag_apply,Matrix.mul_apply,mul_sum,Xmat,letter]
 apply sum_congr rfl
 intro i _
 apply sum_congr rfl
 intro j _
 ring

theorem denominator(N:ℕ):
 Gaussian.inner (pairState N) (pairState N)=2*(N:ℂ)^2*(N.factorial:ℂ):=by
 nth_rw 1 [actual_pair_expansion]
 simp only [inner_sum_left,actual_adjoint,actual_second_X,BargmannTransport.inner_add_right,actual_det_norm]
 simp
 ring

#print axioms actual_det_norm
#print axioms denominator
end AdS5CFT4.Protected.GiantLoop
