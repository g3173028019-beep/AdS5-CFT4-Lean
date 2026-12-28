import AdS5CFT4.Moduli.CoulombWZCartanForms

/-! A specific smooth Cartan angular representative in the genuine
exterior algebra of the local coordinate cotangent space. The
coordinate derivative of each 1-form primitive was checked in
CartanForms. For its product of higher forms the ordinary exterior
Leibniz rule and d²=0 are explicit mathematical inputs in the
conditional derivative endpoint, not disguised physical axioms.
The actual telescoping Euler coefficient and normalization follow
from the construction. General non-Abelian global descent is open. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWZ.Angular
open ExteriorAlgebra
open scoped BigOperators

abbrev Form:=ExteriorAlgebra ℝ Chart
def oneForm(v:Chart):Form:=ExteriorAlgebra.ι ℝ v
def curvatureForm(amp:Fin 3→ℝ)(i:Fin 3):Form:=
  amp i • (oneForm (covector (sx i))*oneForm (covector (tx i)))
def alphaForm(amp:Fin 3→ℝ)(i:Fin 3)(z:Chart):Form:=
  cut (rho i z) • oneForm (cov amp i z)
def dAlphaForm(amp:Fin 3→ℝ)(i:Fin 3)(z:Chart):Form:=
  deriv cut (rho i z) • (oneForm (rhoGrad i)*oneForm (cov amp i z))+
  cut (rho i z) • curvatureForm amp i

def horizontalRemainder(amp:Fin 3→ℝ)(i:Fin 3)(z:Chart):Form:=
    curvatureForm amp i-dAlphaForm amp i z

def angularRepresentative(amp:Fin 3→ℝ)(z:Chart):Form:=
    alphaForm amp 0 z*curvatureForm amp 1*curvatureForm amp 2+
    horizontalRemainder amp 0 z*alphaForm amp 1 z*curvatureForm amp 2+
    horizontalRemainder amp 0 z*horizontalRemainder amp 1 z*alphaForm amp 2 z

/-- Standard exterior product differentiation of this particular
representative, once the closure of F and H=F-dα is used. -/
def productRuleDerivative(amp:Fin 3→ℝ)(z:Chart):Form:=
    dAlphaForm amp 0 z*curvatureForm amp 1*curvatureForm amp 2+
    horizontalRemainder amp 0 z*dAlphaForm amp 1 z*curvatureForm amp 2+
    horizontalRemainder amp 0 z*horizontalRemainder amp 1 z*dAlphaForm amp 2 z

theorem plateau_remainder_zero(amp:Fin 3→ℝ)(i:Fin 3)(z:Chart)
    (hp:1/4≤rho i z):horizontalRemainder amp i z=0:=by
  simp [horizontalRemainder,dAlphaForm,cut_one hp,cut_deriv_zero_high hp]

theorem rho_plateau (z:Chart):1/4<rho 0 z∨1/4<rho 1 z∨1/4<rho 2 z:=by
  simpa [rho] using some_plateau (z 0) (z 1)

theorem remainder_product_zero (amp:Fin 3→ℝ)(z:Chart):
    horizontalRemainder amp 0 z*horizontalRemainder amp 1 z*horizontalRemainder amp 2 z=0:=by
  rcases rho_plateau z with h|h|h
  · rw [plateau_remainder_zero amp 0 z h.le,zero_mul,zero_mul]
  · rw [plateau_remainder_zero amp 1 z h.le,mul_zero,zero_mul]
  · rw [plateau_remainder_zero amp 2 z h.le,mul_zero]

theorem telescoping_Euler(amp:Fin 3→ℝ)(z:Chart):
    productRuleDerivative amp z=
      curvatureForm amp 0*curvatureForm amp 1*curvatureForm amp 2-
      horizontalRemainder amp 0 z*horizontalRemainder amp 1 z*horizontalRemainder amp 2 z:=by
  unfold productRuleDerivative horizontalRemainder
  noncomm_ring

theorem selected_Euler(amp:Fin 3→ℝ)(z:Chart):
    productRuleDerivative amp z=curvatureForm amp 0*curvatureForm amp 1*curvatureForm amp 2:=by
  rw [telescoping_Euler,remainder_product_zero,sub_zero]

/-- The actual Cartan primitive derivative equals the Euler polynomial
under the standard precise product-rule readout of the original
5-form. This does not assume that Euler coefficient. -/
theorem derivative_from_product_rule (amp:Fin 3→ℝ)(z:Chart)(actualDerivative:Form)
    (leibniz:actualDerivative=productRuleDerivative amp z):
    actualDerivative=curvatureForm amp 0*curvatureForm amp 1*curvatureForm amp 2:=by
  rw [leibniz,selected_Euler]

/-- The two vertical derivatives and the remaining angular one-form
are the only wedge monomial at vanishing external source. -/
theorem zero_source_curvature(i:Fin 3):curvatureForm 0 i=0:=by simp [curvatureForm]
theorem vertical_representative(z:Chart):
    angularRepresentative 0 z=dAlphaForm 0 0 z*dAlphaForm 0 1 z*alphaForm 0 2 z:=by
  unfold angularRepresentative horizontalRemainder
  simp only [zero_source_curvature,mul_zero,zero_mul,zero_sub,zero_add,neg_mul,mul_neg,neg_neg]

theorem vertical_coefficient(z:Chart):
    angularRepresentative 0 z=
      verticalDensity (z 0) (z 1) •
      (oneForm (covector 0)*oneForm (covector (angle 0))*
       oneForm (covector 1)*oneForm (covector (angle 1))*oneForm (covector (angle 2))) :=by
  rw [vertical_representative]
  have H(i:Fin 3):cov 0 i z=covector (angle i):=by funext j;simp [cov]
  simp [dAlphaForm,alphaForm,zero_source_curvature,H,rho,rhoGrad,verticalDensity,
    smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc]
  congr 1
  ring

#print axioms plateau_remainder_zero
#print axioms selected_Euler
#print axioms derivative_from_product_rule
#print axioms vertical_coefficient
end AdS5CFT4.Moduli.CoulombWZ.Angular
