import AdS5CFT4.Moduli.TenS5ChiralHermitianScalarSource
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHermitianHessian
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianScalarSource
open AdS5CFT4.Moduli.ChiralBreathingPage (Sphere yOf real_coord)
open AdS5CFT4.Protected.RoundFive (mean harmonic scalar mean_sum mean_smul)
open AdS5CFT4.Protected.HopfAmbient (harmonic_cont coord_cont actual_covariance mean_add_ground)
open scoped BigOperators
lemma ord_first(a b c:Axis):ord b a c= -ord a b c:=by
 by_cases h1:a=b
 · subst b;simp [ord]
 by_cases h2:a=c
 · subst c;simp [ord]
 by_cases h3:b=c
 · subst c;simp [ord]
 rcases lt_or_gt_of_ne h1 with h|h
 · simp [ord,h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3,h,not_lt_of_ge h.le] <;>split_ifs <;>norm_num
 · simp [ord,h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3,h,not_lt_of_ge h.le] <;>split_ifs <;>norm_num
lemma ord_last(a b c:Axis):ord a c b= -ord a b c:=by
 by_cases h1:a=b
 · subst b;simp [ord]
 by_cases h2:a=c
 · subst c;simp [ord]
 by_cases h3:b=c
 · subst c;simp [ord]
 rcases lt_or_gt_of_ne h3 with h|h
 · simp [ord,h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3,h,not_lt_of_ge h.le] <;>split_ifs <;>norm_num
 · simp [ord,h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3,h,not_lt_of_ge h.le] <;>split_ifs <;>norm_num
lemma alpha_first(A:AData)(a b c:Axis):alpha A b a c= -alpha A a b c:=by
 unfold alpha;rw [ord_first,show ChiralHermitianGram.code b a c=ChiralHermitianGram.code a b c by unfold ChiralHermitianGram.code;ring];ring
lemma alpha_last(A:AData)(a b c:Axis):alpha A a c b= -alpha A a b c:=by
 unfold alpha;rw [ord_last,show ChiralHermitianGram.code a c b=ChiralHermitianGram.code a b c by unfold ChiralHermitianGram.code;ring];ring
lemma beta_first(A:AData)(a b c:Axis):beta A b a c= -beta A a b c:=by
 unfold beta;rw [ord_first,show ChiralHermitianGram.code b a c=ChiralHermitianGram.code a b c by unfold ChiralHermitianGram.code;ring,show b.val+a.val+c.val=a.val+b.val+c.val by omega];ring
lemma beta_last(A:AData)(a b c:Axis):beta A a c b= -beta A a b c:=by
 unfold beta;rw [ord_last,show ChiralHermitianGram.code a c b=ChiralHermitianGram.code a b c by unfold ChiralHermitianGram.code;ring,show a.val+c.val+b.val=a.val+b.val+c.val by omega];ring
/-- Actual conversion between ordered component contraction and
ascending form basis. No expansion of the chiral coefficients. -/
lemma pair_double(F:Axis→Axis→ℝ)(sw:∀a b,F a b=F b a)(di:∀a,F a a=0):
 (∑a:Axis,∑b:Axis,F a b)=2*(∑z∈pairs,F z.1 z.2):=by
 unfold pairs;rw [sum_filter,Fintype.sum_prod_type]
 norm_num [Fin.sum_univ_succ]
 simp only [di,sw 1 0,sw 2 0,sw 2 1,sw 3 0,sw 3 1,sw 3 2,sw 4 0,sw 4 1,sw 4 2,sw 4 3,sw 5 0,sw 5 1,sw 5 2,sw 5 3,sw 5 4];ring
def gramTerm(A:AData)(i j a b:Axis):ℝ:=alpha A i a b*alpha A j a b+beta A i a b*beta A j a b
lemma actual_ordered(A:AData)(i j:Axis):
 (∑a:Axis,∑b:Axis,gramTerm A i j a b)=2*gram A i j:=by
 apply pair_double
 · intro a b;unfold gramTerm;rw [alpha_last A i a b,alpha_last A j a b,beta_last A i a b,beta_last A j a b];ring
 · intro a;unfold gramTerm
   have h1:alpha A i a a=0:=by linarith [alpha_last A i a a]
   have h2:beta A i a a=0:=by linarith [beta_last A i a a]
   simp [h1,h2]
def ambientS(A:AData)(i j:Axis):ℝ:=∑a:Axis,∑k:Axis,(alpha A a i k*alpha A a j k+beta A a i k*beta A a j k)
lemma actual_ambientS(A:AData)(i j:Axis):ambientS A i j=2*mag2 A*delta i j:=by
 have E (a k:Axis):alpha A a i k*alpha A a j k+beta A a i k*beta A a j k=gramTerm A i j a k:=by
  unfold gramTerm;rw [alpha_first A i a k,alpha_first A j a k,beta_first A i a k,beta_first A j a k];ring
 unfold ambientS;simp_rw [E];rw [actual_ordered,actual_hermitian_gram];ring
def rawS(A:AData)(y:Vec)(i j:Axis):ℝ:=∑k:Axis,(rA A y i k*rA A y j k+rB A y i k*rB A y j k)
lemma radial_swap(A:AData)(y:Vec)(i j:Axis):rA A y j i= -rA A y i j ∧ rB A y j i= -rB A y i j:=by
 constructor
 · unfold rA;simp_rw [alpha_last A _ i j,mul_neg,sum_neg_distrib]
 · unfold rB;simp_rw [beta_last A _ i j,mul_neg,sum_neg_distrib]
lemma actual_traceS(A:AData)(y:Vec):(∑i:Axis,rawS A y i i)=2*radialNorm A y:=by
 unfold rawS radialNorm;simp_rw [←pow_two]
 apply pair_double
 · intro a b;obtain ⟨H,K⟩:=radial_swap A y a b;rw [H,K];ring
 · intro a
   obtain ⟨H,K⟩:=radial_swap A y a a
   have P:rA A y a a=0:=by linarith
   have Q:rB A y a a=0:=by linarith
   simp [P,Q]
#print axioms actual_ambientS
#print axioms actual_traceS
end AdS5CFT4.Moduli.ChiralHermitianHessian
