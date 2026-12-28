import AdS5CFT4.Protected.GiantDeterminantGradient
import AdS5CFT4.Perturbative.OneLoopPositive
/-! Actual color covariance for the single-X, one-cofactor
lowered state. This uses the measured determinant cofactor norm,
not a model of independent determinant minors. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Finset Matrix MvPolynomial
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical
def adj(N:ℕ):Matrix (Fin N) (Fin N) (P N):=(Zmat N).adjugate

lemma adj_tag(N:ℕ)(i j:Fin N):
 adj N i j=rename (zTag N) (GiantCofactor.cofactor j i):=by
 unfold adj
 rw [←original_tag_matrix,←RingHom.map_adjugate]
 change rename (zTag N) ((Exterior.entries N).adjugate i j)=_
 rw [Matrix.adjugate_apply]
 rfl

lemma adj_no_X(N:ℕ)(a b i j:Fin N):
 pderiv (false,a,b) (adj N i j)=0:=by
 rw [adj_tag]
 apply pderiv_eq_zero_of_notMem_vars
 intro H
 obtain ⟨e,_,he⟩:=mem_vars_rename (zTag N) _ H
 have S:=congrArg Prod.fst he
 cases S

theorem actual_cofactor_pair(n:ℕ)(a b c d e f g h:Fin (n+1)):
 Gaussian.inner (Xmat (n+1) a b*adj (n+1) c d) (Xmat (n+1) e f*adj (n+1) g h)=
 if a=e∧b=f∧c=g∧d=h then (n.factorial:ℂ) else 0:=by
 change Gaussian.inner (X (false,a,b)*adj (n+1) c d) (X (false,e,f)*adj (n+1) g h)=_
 rw [actual_adjoint,pderiv_mul,adj_no_X,mul_zero,add_zero,pderiv_X]
 by_cases H:a=e∧b=f
 · obtain ⟨rfl,rfl⟩:=H
   simp only [Pi.single_eq_same,one_mul,true_and]
   rw [adj_tag,adj_tag,gaussian_rename_isometry,GiantCofactor.cofactor_covariance]
   simp [and_comm]
 · simp [Pi.single_apply,Prod.ext_iff,H,eq_comm,Gaussian.inner_coeff]
   intro A B _ _;exact (H ⟨A,B⟩).elim

def left(n:ℕ)(i j:Fin (n+1)):P (n+1):=(Xmat (n+1)*adj (n+1)) i j
def right(n:ℕ)(i j:Fin (n+1)):P (n+1):=(adj (n+1)*Xmat (n+1)) i j

theorem left_gram(n:ℕ)(i j:Fin (n+1)):
 Gaussian.inner (left n i j) (left n i j)=(n+1:ℕ)* (n.factorial:ℂ):=by
 unfold left
 simp only [Matrix.mul_apply,inner_sum_left,inner_sum_right,actual_cofactor_pair]
 simp

theorem right_gram(n:ℕ)(i j:Fin (n+1)):
 Gaussian.inner (right n i j) (right n i j)=(n+1:ℕ)* (n.factorial:ℂ):=by
 unfold right
 simp only [Matrix.mul_apply]
 simp_rw [mul_comm (adj _ _ _) (Xmat _ _ _),inner_sum_left,inner_sum_right,actual_cofactor_pair]
 simp

theorem cross_gram(n:ℕ)(i j:Fin (n+1)):
 Gaussian.inner (left n i j) (right n i j)=if i=j then (n.factorial:ℂ) else 0:=by
 unfold left right
 simp only [Matrix.mul_apply]
 simp_rw [mul_comm (adj _ _ _) (Xmat _ _ _),inner_sum_left,inner_sum_right,actual_cofactor_pair]
 by_cases H:i=j
 · subst j
   rw [sum_eq_single i]
   · simp
   · intro k _ hk
     simp [hk,hk.symm]
   · simp
 · rw [if_neg H]
   apply sum_eq_zero
   intro k _
   apply sum_eq_zero
   intro l _
   rw [if_neg (fun A=>H (A.2.2.1.symm.trans A.2.1))]

#print axioms actual_cofactor_pair
#print axioms left_gram
#print axioms right_gram
#print axioms cross_gram
end AdS5CFT4.Protected.GiantLoop
