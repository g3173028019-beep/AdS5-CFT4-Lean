import AdS5CFT4.Perturbative.BargmannTransport
import Mathlib.LinearAlgebra.Matrix.Trace
noncomputable section
namespace AdS5CFT4.Protected.OrthogonalSkew
open Finset MvPolynomial Matrix
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_add_right inner_sub_left inner_sub_right inner_sum_left inner_sum_right)
open scoped Classical ComplexConjugate BigOperators
abbrev E(M:ℕ):= {p:Fin M×Fin M // p.1<p.2}
abbrev P(M:ℕ):=MvPolynomial (E M) ℂ
def A(M:ℕ):Matrix (Fin M) (Fin M) (P M):=fun i j=>if h:i<j then X ⟨(i,j),h⟩ else if h:j<i then -X ⟨(j,i),h⟩ else 0
def cov{M:ℕ}(i j k l:Fin M):ℂ:=(if i=k∧j=l then 1 else 0)-(if i=l∧j=k then 1 else 0)
variable {M:ℕ}
lemma actual_skew(i j:Fin M):A M i j= -A M j i:=by
 rcases lt_trichotomy i j with h|h|h
 · simp [A,h,not_lt_of_gt h]
 · subst j;simp [A]
 · simp [A,h,not_lt_of_gt h]
lemma inner_negL(B C:P M):Gaussian.inner (-B) C= -Gaussian.inner B C:=by
 rw [←zero_sub B,inner_sub_left];simp [Gaussian.inner_coeff]
lemma inner_negR(B C:P M):Gaussian.inner B (-C)= -Gaussian.inner B C:=by
 rw [←zero_sub C,inner_sub_right];simp [Gaussian.inner_coeff]
lemma actual_X_pair(e f:E M):Gaussian.inner (X e:P M) (X f)=if e=f then 1 else 0:=by
 rw [←mul_one (X e:P M),actual_adjoint]
 by_cases H:e=f <;>simp [pderiv_X,Pi.single_apply,H,Gaussian.inner_coeff,Gaussian.multiplicity]
lemma actual_Xsq_pair(e f:E M):Gaussian.inner ((X e:P M)^2) ((X f)^2)=if e=f then 2 else 0:=by
 rw [pow_two,pow_two,actual_adjoint,pderiv_mul]
 by_cases H:e=f
 · subst f;rw [pderiv_X_self,one_mul,mul_one,inner_add_right,actual_X_pair];norm_num
 · simp [pderiv_X_of_ne (Ne.symm H),Gaussian.inner_coeff,H]
lemma cov_swapL(i j k l:Fin M):cov j i k l= -cov i j k l:=by
 simp only [cov,and_comm (j=k) (i=l),and_comm (j=l) (i=k)];ring
lemma cov_swapR(i j k l:Fin M):cov i j l k= -cov i j k l:=by unfold cov;ring
lemma upper_pair(i j k l:Fin M)(h:i<j)(g:k<l):
 Gaussian.inner (A M i j) (A M k l)=cov i j k l ∧
 Gaussian.inner ((A M i j)^2) ((A M k l)^2)=2*cov i j k l^2:=by
 have B:¬(i=l∧j=k):=by rintro ⟨rfl,rfl⟩;exact (lt_asymm h g)
 have Q:(⟨(i,j),h⟩:E M)=⟨(k,l),g⟩ ↔ i=k∧j=l:=by simp [Subtype.ext_iff,Prod.ext_iff]
 constructor
 · simp [A,h,g,actual_X_pair,Q,cov,B]
 · simp only [A,dif_pos h,dif_pos g,actual_Xsq_pair,Q,cov,if_neg B,sub_zero]
   split <;>norm_num
lemma upper_any(i j k l:Fin M)(h:i<j):
 Gaussian.inner (A M i j) (A M k l)=cov i j k l ∧
 Gaussian.inner ((A M i j)^2) ((A M k l)^2)=2*cov i j k l^2:=by
 rcases lt_trichotomy k l with g|g|g
 · exact upper_pair i j k l h g
 · subst l;simp [A,cov,Gaussian.inner_coeff]
 · obtain ⟨B,C⟩:=upper_pair i j l k h g
   constructor
   · rw [actual_skew k l,inner_negR,B,cov_swapR,neg_neg]
   · rw [actual_skew k l,neg_pow_two,C,cov_swapR,neg_pow_two]
theorem actual_skew_pair(i j k l:Fin M):
 Gaussian.inner (A M i j) (A M k l)=cov i j k l ∧
 Gaussian.inner ((A M i j)^2) ((A M k l)^2)=2*cov i j k l^2:=by
 rcases lt_trichotomy i j with h|h|h
 · exact upper_any i j k l h
 · subst j;simp [A,cov,and_comm,Gaussian.inner_coeff]
 · obtain ⟨B,C⟩:=upper_any j i k l h
   constructor
   · rw [actual_skew i j,inner_negL,B,cov_swapL,neg_neg]
   · rw [actual_skew i j,neg_pow_two,C,cov_swapL,neg_pow_two]
lemma actual_skew_cov(i j k l:Fin M):Gaussian.inner (A M i j) (A M k l)=cov i j k l:=(actual_skew_pair i j k l).1
lemma actual_skew_square_cov(i j k l:Fin M):Gaussian.inner ((A M i j)^2) ((A M k l)^2)=2*cov i j k l^2:=(actual_skew_pair i j k l).2
lemma cov_sq(i j k l:Fin M)(h:i≠j):cov i j k l^2=(if i=k∧j=l then 1 else 0)+(if i=l∧j=k then 1 else 0):=by
 by_cases U:i=k∧j=l <;>by_cases V:i=l∧j=k
 · exact False.elim (h (U.1.trans V.2.symm))
 all_goals simp [cov,U,V] <;>norm_num
lemma sum_cov_sq(i j:Fin M):(∑k:Fin M,∑l:Fin M,cov i j k l^2)=if i=j then 0 else 2:=by
 by_cases h:i=j
 · subst j;simp [cov,and_comm]
 · simp_rw [cov_sq _ _ _ _ h,sum_add_distrib,ite_and]
   simp [h,sum_ite_eq,sum_ite_eq']
lemma sum_offdiag_two(i:Fin M):(∑j:Fin M,if i=j then (0:ℂ) else 2)=2*((M:ℂ)-1):=by
 have Q(j:Fin M):(if i=j then (0:ℂ) else 2)=2-(if i=j then 2 else 0):=by split <;>norm_num
 simp_rw [Q,sum_sub_distrib];simp [sum_ite_eq',sum_const,nsmul_eq_mul] <;>ring
def T2(M:ℕ):P M:=Matrix.trace (A M^2)
lemma actual_trace_square(M:ℕ):T2 M= -(∑i:Fin M,∑j:Fin M,(A M i j)^2):=by
 rw [T2,pow_two,Matrix.trace]
 simp only [Matrix.diag,Matrix.mul_apply,←sum_neg_distrib]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 rw [actual_skew j i,pow_two];ring
theorem actual_SO_quadratic_norm(M:ℕ):Gaussian.inner (T2 M) (T2 M)=4*(M:ℂ)*((M:ℂ)-1):=by
 rw [actual_trace_square,inner_negL,inner_negR,neg_neg]
 simp_rw [inner_sum_left,inner_sum_right,actual_skew_square_cov,←mul_sum,sum_cov_sq,sum_offdiag_two]
 simp [sum_const,nsmul_eq_mul] <;>ring
#print axioms actual_skew_cov
#print axioms actual_skew_square_cov
#print axioms actual_SO_quadratic_norm
end AdS5CFT4.Protected.OrthogonalSkew
