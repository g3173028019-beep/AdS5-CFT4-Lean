import AdS5CFT4.Protected.TraceColorWardGenerators
import AdS5CFT4.Perturbative.BargmannTransport
/-! The full matrix of actual first-derivative Gaussian overlaps
obeys the finite-color adjoint Ward relations. No arbitrary scalar
ansatz for the color-reduced density matrix is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.InvariantGradient
open MvPolynomial Finset
open AdS5CFT4.Protected.OneBridge (leftColor rightColor actual_color_Ward)
open AdS5CFT4.Protected.SingleParticle (invariantU)
open AdS5CFT4.Protected.TraceSplit (P)
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate
variable {N:ℕ}

def Q(a b:Fin N)(F:P N):P N:=leftColor a b F-rightColor a b F
def g(F G:P N)(u v k l:Fin N):ℂ:=Gaussian.inner (pderiv (u,v) F) (pderiv (k,l) G)

lemma left_derivative(a b u v:Fin N)(F:P N):
 pderiv (u,v) (leftColor a b F)=
 leftColor a b (pderiv (u,v) F)+(if u=a then pderiv (b,v) F else 0):=by
 change pderiv (u,v) (∑i:Fin N,X (a,i)*pderiv (b,i) F)=_ 
 simp only [map_sum,pderiv_mul,sum_add_distrib,pderiv_comm (u,v) _ F]
 change _=(∑i:Fin N,X (a,i)*pderiv (b,i) (pderiv (u,v) F))+_
 rw [add_comm]
 congr 1
 by_cases H:u=a
 · subst u
   rw [sum_eq_single v]
   · simp [pderiv_X]
   · intro i _ hi;simp [pderiv_X,Pi.single_apply,hi,Ne.symm hi]
   · simp
 · simp [pderiv_X,Pi.single_apply,H,Ne.symm H]

lemma right_derivative(a b u v:Fin N)(F:P N):
 pderiv (u,v) (rightColor a b F)=
 rightColor a b (pderiv (u,v) F)+(if v=b then pderiv (u,a) F else 0):=by
 change pderiv (u,v) (∑i:Fin N,X (i,b)*pderiv (i,a) F)=_
 simp only [map_sum,pderiv_mul,sum_add_distrib,pderiv_comm (u,v) _ F]
 change _=(∑i:Fin N,X (i,b)*pderiv (i,a) (pderiv (u,v) F))+_
 rw [add_comm]
 congr 1
 by_cases H:v=b
 · subst v
   rw [sum_eq_single u]
   · simp [pderiv_X]
   · intro i _ hi;simp [pderiv_X,Pi.single_apply,hi,Ne.symm hi]
   · simp
 · simp [pderiv_X,Pi.single_apply,H,Ne.symm H]

lemma gradient_action(a b u v:Fin N)(F:P N)(h:Q a b F=0):
 Q a b (pderiv (u,v) F)=
 (if v=b then pderiv (u,a) F else 0)-(if u=a then pderiv (b,v) F else 0):=by
 have E:=congrArg (fun A:P N=>pderiv (u,v) A) h
 simp only [Q,map_sub,map_zero,left_derivative,right_derivative] at E
 unfold Q
 linear_combination E

lemma left_adjoint(a b:Fin N)(F G:P N):
 Gaussian.inner (leftColor a b F) G=Gaussian.inner F (leftColor b a G):=by
 change Gaussian.inner (∑i:Fin N,X (a,i)*pderiv (b,i) F) G=
   Gaussian.inner F (∑i:Fin N,X (b,i)*pderiv (a,i) G)
 rw [inner_sum_left,inner_sum_right]
 apply sum_congr rfl
 intro i _
 rw [actual_adjoint,←inner_conj,←actual_adjoint,inner_conj]
lemma right_adjoint(a b:Fin N)(F G:P N):
 Gaussian.inner (rightColor a b F) G=Gaussian.inner F (rightColor b a G):=by
 change Gaussian.inner (∑i:Fin N,X (i,b)*pderiv (i,a) F) G=
   Gaussian.inner F (∑i:Fin N,X (i,a)*pderiv (i,b) G)
 rw [inner_sum_left,inner_sum_right]
 apply sum_congr rfl
 intro i _
 rw [actual_adjoint,←inner_conj,←actual_adjoint,inner_conj]
lemma Q_adjoint(a b:Fin N)(F G:P N):
 Gaussian.inner (Q a b F) G=Gaussian.inner F (Q b a G):=by
 rw [Q,Q,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,left_adjoint,right_adjoint]

theorem measured_gradient_Ward(F G:P N)(a b u v k l:Fin N)
 (hf:Q a b F=0)(hg:Q b a G=0):
 (if v=b then g F G u a k l else 0)-(if u=a then g F G b v k l else 0)=
 (if l=a then g F G u v k b else 0)-(if k=b then g F G u v a l else 0):=by
 have E:=Q_adjoint a b (pderiv (u,v) F) (pderiv (k,l) G)
 rw [gradient_action _ _ _ _ F hf,gradient_action _ _ _ _ G hg,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right] at E
 have L(A:P N):Gaussian.inner (0:P N) A=0:=by simp [Gaussian.inner_coeff]
 have R(A:P N):Gaussian.inner A (0:P N)=0:=by simp [Gaussian.inner_coeff]
 unfold g
 split_ifs at * <;>simpa only [L,R] using E

theorem invariant_gradient_Ward{p q:ℕ}(F G:P N)(DF:F.IsHomogeneous p)(DG:G.IsHomogeneous q)
 (IF:invariantU F)(IG:invariantU G)(a b u v k l:Fin N):
 (if v=b then g F G u a k l else 0)-(if u=a then g F G b v k l else 0)=
 (if l=a then g F G u v k b else 0)-(if k=b then g F G u v a l else 0):=by
 apply measured_gradient_Ward
 · exact sub_eq_zero.mpr (actual_color_Ward _ _ F DF IF)
 · exact sub_eq_zero.mpr (actual_color_Ward _ _ G DG IG)

#print axioms gradient_action
#print axioms Q_adjoint
#print axioms invariant_gradient_Ward
end AdS5CFT4.Protected.InvariantGradient
