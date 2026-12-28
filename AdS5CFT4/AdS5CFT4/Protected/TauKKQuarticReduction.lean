import AdS5CFT4.Protected.TauKKQuarticJet
/-! Integrating the genuine local nonlinear sigma density over
the compact sphere, with the exact external and internal angular
moments. The normalizable degree-n+1 family has its original
quadratic KK mass and an independent fourth-order gradient
coefficient, which is not the quadratic eigenvalue reused. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
open Complex Real MeasureTheory Finset InternalTwo
open AdS5CFT4.Protected.Tau
open AdS5CFT4.Protected.Tau.Disk
open scoped Classical ComplexConjugate

def reducedQuadratic{n:ℕ}(P L:ℝ)(g:Metric n)(k:ℕ)(f:ℂ)(v:Fin n→ℂ):ℝ:=
 P*(∫s:RoundFive.S,-2*jetPair (blockMetric g L) (fullJet k s f v) ∂RoundFive.angular)
def reducedQuartic{n:ℕ}(P L:ℝ)(g:Metric n)(k:ℕ)(f:ℂ)(v:Fin n→ℂ):ℝ:=
 P*(∫s:RoundFive.S,(quarticC (blockMetric g L) (f*selectedGlobal k s) (star (f*selectedGlobal k s))
     (fullJet k s f v) (fun i=>star (fullJet k s f v i))).re ∂RoundFive.angular)

lemma grad_integrable(k:ℕ):
 Integrable (fun s:RoundFive.S=>∑i:Axis,normSq (tangentGradient (k+1) s i)) RoundFive.angular:=by
 simp_rw [tangent_norm_read]
 exact ((selected_integrable k).const_mul _).sub ((selected_integrable (k+1)).const_mul _)

lemma four_integrable(k:ℕ):
 Integrable (fun s:RoundFive.S=>(normSq (selectedGlobal k s))^2) RoundFive.angular:=by
 simp_rw [pow_two,mode_product]
 exact selected_integrable (k+k)

lemma grad_four_integrable(k:ℕ):
 Integrable (fun s:RoundFive.S=>normSq (selectedGlobal (k+1) s)*
  ∑i:Axis,normSq (tangentGradient (k+1) s i)) RoundFive.angular:=by
 simp_rw [derivative_product_read]
 exact ((selected_integrable (2*k+1)).const_mul _).sub ((selected_integrable (2*k+2)).const_mul _)

theorem actual_reduced_quadratic{n:ℕ}(P L:ℝ)(g:Metric n)(k:ℕ)(f:ℂ)(v:Fin n→ℂ):
 reducedQuadratic P L g (k+1) f v= -2*P*externalAngularNorm (k+1)*
 (jetPair g v+((k:ℝ)+1)*((k:ℝ)+5)/L^2*normSq f):=by
 unfold reducedQuadratic
 simp_rw [actual_product_jet]
 rw [integral_const_mul,integral_add ((selected_integrable (k+1)).mul_const _) ((grad_integrable k).const_mul _),
   integral_mul_const,integral_const_mul]
 change P*(-2*(externalAngularNorm (k+1)*jetPair g v+normSq f/L^2*gradientIntegral (k+1)))=_
 rw [measured_gradient_eigen]
 ring

theorem actual_reduced_quartic{n:ℕ}(P L:ℝ)(g:Metric n)(hg:∀i j,g i j=g j i)(k:ℕ)(f:ℂ)(v:Fin n→ℂ):
 reducedQuartic P L g (k+1) f v= -4*P*angularFour (k+1)*normSq f*
  (jetPair g v+((k:ℝ)+1)*((k:ℝ)+3)/L^2*normSq f):=by
 unfold reducedQuartic
 simp_rw [actual_local_quartic g hg,Complex.ofReal_re]
 rw [integral_const_mul,integral_add ((four_integrable (k+1)).mul_const _) ((grad_four_integrable k).const_mul _),
   integral_mul_const,integral_const_mul]
 change P*((-4*normSq f)*(angularFour (k+1)*jetPair g v+normSq f/L^2*angularDerivFour (k+1)))=_
 rw [actual_derivative_integral]
 ring

#print axioms actual_reduced_quadratic
#print axioms actual_reduced_quartic
end AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
