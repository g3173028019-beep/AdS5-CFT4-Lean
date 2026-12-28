import AdS5CFT4.Protected.TwoLoopBPSLiteralColorWard
import AdS5CFT4.Perturbative.BargmannTransport
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate
variable {K N:ℕ}
lemma left_color_diff(a:Fin K)(u v i j:Fin N)(F:Poly K N):
 pderiv (a,(i,j)) (∑r:Fin N,X (a,v,r)*pderiv (a,(u,r)) F)=
 (∑r:Fin N,X (a,v,r)*pderiv (a,(u,r)) (pderiv (a,(i,j)) F))+(if i=v then pderiv (a,(u,j)) F else 0):=by
 simp only [map_sum,pderiv_mul,sum_add_distrib,pderiv_comm (a,(i,j)) _ F]
 rw [add_comm];congr 1
 by_cases H:i=v
 · subst i
   rw [sum_eq_single j]
   · simp [pderiv_X]
   · intro r _ hr;simp [pderiv_X,Pi.single_apply,hr,Ne.symm hr]
   · simp
 · simp [pderiv_X,Pi.single_apply,H,Ne.symm H]
lemma right_color_diff(a:Fin K)(u v i j:Fin N)(F:Poly K N):
 pderiv (a,(i,j)) (∑r:Fin N,X (a,r,u)*pderiv (a,(r,v)) F)=
 (∑r:Fin N,X (a,r,u)*pderiv (a,(r,v)) (pderiv (a,(i,j)) F))+(if j=u then pderiv (a,(i,v)) F else 0):=by
 simp only [map_sum,pderiv_mul,sum_add_distrib,pderiv_comm (a,(i,j)) _ F]
 rw [add_comm];congr 1
 by_cases H:j=u
 · subst j
   rw [sum_eq_single i]
   · simp [pderiv_X]
   · intro r _ hr;simp [pderiv_X,Pi.single_apply,hr,Ne.symm hr]
   · simp
 · simp [pderiv_X,Pi.single_apply,H,Ne.symm H]
lemma actual_gradient_action(a:Fin K)(u v i j:Fin N)(F:Poly K N)(h:literalColorL a u v F=0):
 literalColorL a u v (pderiv (a,(i,j)) F)=
 (if j=u then pderiv (a,(i,v)) F else 0)-(if i=v then pderiv (a,(u,j)) F else 0):=by
 have E:=congrArg (fun A:Poly K N=>pderiv (a,(i,j)) A) h
 simp only [literalColorL,map_sub,map_zero,left_color_diff,right_color_diff] at E
 unfold literalColorL
 linear_combination E
lemma actual_color_adjoint(a:Fin K)(u v:Fin N)(F G:Poly K N):
 Gaussian.inner (literalColorL a u v F) G=Gaussian.inner F (literalColorL a v u G):=by
 have T (e f:Coord K N):Gaussian.inner (X f*pderiv e F) G=Gaussian.inner F (X e*pderiv f G):=by
   rw [actual_adjoint,←inner_conj,←actual_adjoint,inner_conj]
 have L:Gaussian.inner (∑r:Fin N,X (a,v,r)*pderiv (a,(u,r)) F) G=Gaussian.inner F (∑r:Fin N,X (a,u,r)*pderiv (a,(v,r)) G):=by
   rw [inner_sum_left,inner_sum_right];apply sum_congr rfl;intro r _
   exact T (a,u,r) (a,v,r)
 have R:Gaussian.inner (∑r:Fin N,X (a,r,u)*pderiv (a,(r,v)) F) G=Gaussian.inner F (∑r:Fin N,X (a,r,v)*pderiv (a,(r,u)) G):=by
   rw [inner_sum_left,inner_sum_right];apply sum_congr rfl;intro r _
   exact T (a,r,v) (a,r,u)
 unfold literalColorL
 rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,L,R]
def literalGrad(a:Fin K)(F:Poly K N)(i j k l:Fin N):ℂ:=Gaussian.inner (pderiv (a,(i,j)) F) (pderiv (a,(k,l)) F)
def literalGradLaw(B:Fin N→Fin N→Fin N→Fin N→ℂ):Prop:=∀u v i j k l:Fin N,
 (if j=u then B i v k l else 0)-(if i=v then B u j k l else 0)=
 (if l=v then B i j k u else 0)-(if k=u then B i j v l else 0)
theorem measured_literal_gradient_Ward(a:Fin K)(F:Poly K N)(h:∀u v:Fin N,literalColorL a u v F=0):
 literalGradLaw (literalGrad a F):=by
 intro u v i j k l
 have A:=actual_color_adjoint a u v (pderiv (a,(i,j)) F) (pderiv (a,(k,l)) F)
 rw [actual_gradient_action _ _ _ _ _ F (h u v),actual_gradient_action _ _ _ _ _ F (h v u),AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right] at A
 have L (Q:Poly K N):Gaussian.inner (0:Poly K N) Q=0:=by simp [Gaussian.inner_coeff]
 have R (Q:Poly K N):Gaussian.inner Q (0:Poly K N)=0:=by simp [Gaussian.inner_coeff]
 unfold literalGrad
 split_ifs at * <;> simpa only [L,R] using A
theorem measured_trace_gradient_Ward(a:Fin K)(k:ℕ):literalGradLaw (literalGrad a (pureTrace N a (k+1))):=
 measured_literal_gradient_Ward a _ (fun u v=>actual_trace_color_Ward a u v k)
#print axioms actual_gradient_action
#print axioms actual_color_adjoint
#print axioms measured_trace_gradient_Ward
end AdS5CFT4.Protected.TwoLoopBPS
