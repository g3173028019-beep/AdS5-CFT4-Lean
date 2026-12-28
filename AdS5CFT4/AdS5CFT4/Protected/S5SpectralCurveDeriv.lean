import AdS5CFT4.Protected.S5SpectralHarmonicRank
import AdS5CFT4.Protected.ShapeTensorCurve
/-! Actual first and second real-parameter derivatives of any
Cartesian polynomial evaluated on the true round S5 great
circle. This connects algebraic harmonic polynomials with a
genuine local Laplace–Beltrami operator, rather than equating
the algebraic orbital-Casimir symbol with the geometric wave
operator by definition. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Spectral
open KK.Polarization MixedExchange RoundFive ShapeTensor MvPolynomial Finset
open scoped BigOperators
lemma polynomial_chain(p:P)(f g:ℝ→Six)(t:ℝ)(h:∀i:Axis,HasDerivAt (fun r=>f r i) (g t i) t):
 HasDerivAt (fun r=>eval (f r) p)
  (∑i:Axis,eval (f t) (pderiv i p)*g t i) t:=by
 induction p using MvPolynomial.induction_on with
 | C c =>
   simp only [eval_C,pderiv_C,map_zero,zero_mul,sum_const_zero]
   exact hasDerivAt_const t c
 | add p q hp hq =>
   simp_rw [map_add]
   convert hp.add hq using 1
   simp [add_mul,sum_add_distrib]
 | mul_X p i hp =>
   have H:=hp.mul (h i)
   have E:(∑j:Axis,eval (f t) (pderiv j (p*X i))*g t j)=
     (∑j:Axis,eval (f t) (pderiv j p)*g t j)*f t i+eval (f t) p*g t i:=by
     simp only [pderiv_mul,pderiv_X,Pi.single_apply,map_add,map_mul,eval_X]
     have F(j:Axis):eval (f t) (if i=j then (1:P) else 0)=if i=j then 1 else 0:=by split_ifs <;>simp
     simp_rw [F,add_mul,sum_add_distrib]
     have A:(∑j:Axis,eval (f t) (pderiv j p)*f t i*g t j)=(∑j:Axis,eval (f t) (pderiv j p)*g t j)*f t i:=by
       rw [sum_mul];apply sum_congr rfl;intro j _;ring
     have B:(∑j:Axis,eval (f t) p*(if i=j then 1 else 0)*g t j)=eval (f t) p*g t i:=by
       simp [mul_ite,ite_mul,eq_comm]
     rw [A,B]
   simp_rw [map_mul,eval_X]
   rw [E]
   exact H
def evalReal(p:P)(x:V):ℂ:=eval (castV x) p
def curveEval(p:P)(x e:V):ℝ→ℂ:=fun t=>evalReal p (curve x e t)
lemma actual_first_curve(p:P)(x e:V)(t:ℝ):
 HasDerivAt (curveEval p x e) (∑i:Axis,evalReal (pderiv i p) (curve x e t)*(vel x e t i:ℂ)) t:=by
 exact polynomial_chain p (fun r=>castV (curve x e r)) (fun r=>castV (vel x e r)) t
   (fun i=>(curve_derivative x e t i).ofReal_comp)
lemma actual_second_curve(p:P)(x e:V)(t:ℝ):
 deriv (deriv (curveEval p x e)) t=
 (∑i:Axis,∑j:Axis,evalReal (pderiv j (pderiv i p)) (curve x e t)*(vel x e t j:ℂ)*(vel x e t i:ℂ))-
  ∑i:Axis,evalReal (pderiv i p) (curve x e t)*(curve x e t i:ℂ):=by
 have E:deriv (curveEval p x e)=fun r=>∑i:Axis,evalReal (pderiv i p) (curve x e r)*(vel x e r i:ℂ):=by
   funext r;exact (actual_first_curve p x e r).deriv
 rw [E]
 have A(i:Axis):HasDerivAt (fun r=>evalReal (pderiv i p) (curve x e r)*(vel x e r i:ℂ))
  ((∑j:Axis,evalReal (pderiv j (pderiv i p)) (curve x e t)*(vel x e t j:ℂ))*(vel x e t i:ℂ)-
    evalReal (pderiv i p) (curve x e t)*(curve x e t i:ℂ)) t:=by
   have H:HasDerivAt (fun r:ℝ=>(vel x e r i:ℂ)) (-(curve x e t i:ℂ)) t:=by
     simpa using (curve_second x e t i).ofReal_comp
   convert (actual_first_curve (pderiv i p) x e t).mul H using 1
   · rfl
   · unfold curveEval;ring
 rw [(HasDerivAt.fun_sum (u:=univ) (fun i _=>A i)).deriv]
 simp only [sum_sub_distrib,sum_mul]
lemma curve_zero(x e:V):curve x e 0=x:=by unfold curve;simp [Real.sin_zero,Real.cos_zero]
lemma vel_zero(x e:V):vel x e 0=e:=by unfold vel;simp [Real.sin_zero,Real.cos_zero]
theorem actual_geodesic_Hess(p:P)(x e:V):
 deriv (deriv (curveEval p x e)) 0=
 (∑i:Axis,∑j:Axis,evalReal (pderiv j (pderiv i p)) x*(e j:ℂ)*(e i:ℂ))-
  ∑i:Axis,evalReal (pderiv i p) x*(x i:ℂ):=by
 rw [actual_second_curve,curve_zero,vel_zero]
end AdS5CFT4.Protected.S5Spectral
#print axioms AdS5CFT4.Protected.S5Spectral.polynomial_chain
#print axioms AdS5CFT4.Protected.S5Spectral.actual_geodesic_Hess
