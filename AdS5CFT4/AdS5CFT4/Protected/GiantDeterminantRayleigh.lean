import AdS5CFT4.Protected.GiantDeterminantLowerGram
import AdS5CFT4.Protected.GiantDeterminantJoin
/-! Exact measured positive one-loop energy numerator of the
maximal determinant times a quadratic trace. The normalized
numerator below is a Rayleigh quotient, not an eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Finset Matrix MvPolynomial
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate

lemma zero_derivatives {N:ℕ}(p:P N)(h:oneLoop p=0):derivativeComm p=0:=by
 apply Matrix.ext
 intro i j
 have H:lowerPair j i p=0:=(oneLoop_kernel p).mp h j i
 simpa [lowerPair] using H

lemma actual_lower(n:ℕ)(i j:Fin (n+1)):
 lowerPair i j (pairState (n+1))=(right n j i+right n j i)-(left n j i+left n j i):=by
 unfold lowerPair pairState
 rw [derivativeComm_product,
   zero_derivatives _ (giant_protected _),zero_derivatives _ (pair_protected _),
   true_gradient,false_gradient,pair_grad_X,pair_grad_Z]
 simp [Perturbative.comm,Matrix.add_mul,Matrix.mul_add,adj,left,right,sub_apply,Matrix.add_apply,neg_sub]

lemma cross_reverse(n:ℕ)(i j:Fin (n+1)):
 Gaussian.inner (right n i j) (left n i j)=if i=j then (n.factorial:ℂ) else 0:=by
 rw [←inner_conj,cross_gram]
 split_ifs <;>simp

theorem lower_norm(n:ℕ)(i j:Fin (n+1)):
 Gaussian.inner (lowerPair i j (pairState (n+1))) (lowerPair i j (pairState (n+1)))=
 8*((n+1:ℕ)-(if i=j then (1:ℂ) else 0))*(n.factorial:ℂ):=by
 rw [actual_lower]
 simp only [BargmannTransport.inner_sub_left,BargmannTransport.inner_sub_right,BargmannTransport.inner_add_left,BargmannTransport.inner_add_right,
   left_gram,right_gram,cross_gram,cross_reverse]
 by_cases H:i=j
 · subst j; simp only [ite_true];ring
 · simp only [if_neg H,if_neg (Ne.symm H)];ring

theorem numerator(n:ℕ):
 Gaussian.inner (oneLoop (pairState (n+1))) (pairState (n+1))=
 8*((n+1:ℕ)^2-1:ℂ)*((n+1).factorial:ℂ):=by
 rw [oneLoop_gram]
 simp_rw [lower_norm]
 simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,mul_ite,ite_mul,mul_zero,one_mul]
 simp [Nat.factorial_succ]
 push_cast
 ring

#print axioms actual_lower
#print axioms lower_norm
#print axioms numerator
end AdS5CFT4.Protected.GiantLoop
