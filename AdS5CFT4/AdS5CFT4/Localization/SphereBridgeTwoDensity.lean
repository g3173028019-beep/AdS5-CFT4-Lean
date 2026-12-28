import Mathlib
/-! # Actual normalized two-slice matrix-chain scalar density
Every real Hermitian coordinate of the original quadratic action
has the same positive two-variable Gaussian. The shear of two
independent real Gaussian laws is proved equal to the literal
joint density on Lebesgue product volume, by genuine nonnegative
Fubini and the exact translated Gaussian measure. Then the
three-face-area action is independently completed into those
two squares. This is the zero-instanton Lie-algebra density.
-/
noncomputable section
open ProbabilityTheory MeasureTheory Real
open scoped ENNReal NNReal
namespace AdS5CFT4.Localization.SphereBridge
def shear(α:ℝ)(p:ℝ×ℝ):ℝ×ℝ:=(p.1,α*p.1+p.2)
def shearDensity(u v:ℝ≥0)(α:ℝ)(p:ℝ×ℝ):ℝ≥0∞:=
    gaussianPDF 0 u p.1*gaussianPDF (α*p.1) v p.2
@[fun_prop] theorem shear_meas(α:ℝ):Measurable (shear α):=by unfold shear;fun_prop
@[fun_prop] theorem shear_density_meas(u v:ℝ≥0)(α:ℝ):Measurable (shearDensity u v α):=by
  unfold shearDensity gaussianPDF gaussianPDFReal
  fun_prop
theorem actual_shear_density{u v:ℝ≥0}(U:u≠0)(V:v≠0)(α:ℝ):
    ((gaussianReal 0 u).prod (gaussianReal 0 v)).map (shear α)=
      ((volume:Measure ℝ).prod (volume:Measure ℝ)).withDensity (shearDensity u v α):=by
  refine Measure.ext_of_lintegral _ (fun f hf↦?_)
  rw [lintegral_map hf (shear_meas α)]
  rw [lintegral_prod (fun p↦f (shear α p)) (show AEMeasurable (fun p↦f (shear α p)) _ from (hf.comp (shear_meas α)).aemeasurable),
    lintegral_withDensity_eq_lintegral_mul _ (shear_density_meas u v α) hf]
  let F:ℝ×ℝ→ℝ≥0∞:=fun p↦gaussianPDF (α*p.1) v p.2*f p
  have MF:Measurable F:=by
    unfold F gaussianPDF gaussianPDFReal
    fun_prop
  have E(x:ℝ):
      (∫⁻y:ℝ,f (shear α (x,y)) ∂gaussianReal 0 v)=∫⁻y:ℝ,F (x,y):=by
    have M:Measurable (fun y:ℝ↦f (x,y)):=hf.comp (by fun_prop)
    change (∫⁻y:ℝ,f (x,α*x+y) ∂gaussianReal 0 v)=_
    rw [←lintegral_map M (show Measurable (fun y:ℝ↦α*x+y) by fun_prop),
      gaussianReal_map_const_add,zero_add,gaussianReal_of_var_ne_zero _ V,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) M]
    rfl
  simp_rw [E]
  rw [gaussianReal_of_var_ne_zero _ U,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) MF.lintegral_prod_right']
  have G:Measurable (fun p:ℝ×ℝ↦gaussianPDF 0 u p.1*F p):=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul MF
  have H:(shearDensity u v α*f)=(fun p:ℝ×ℝ↦gaussianPDF 0 u p.1*F p):=by
    funext p;unfold F shearDensity;change _*_*f p=_;rw [mul_assoc]
  rw [H,lintegral_prod _ G.aemeasurable]
  apply lintegral_congr
  intro x
  change gaussianPDF 0 u x*(∫⁻ y:ℝ,F (x,y))=∫⁻y:ℝ,gaussianPDF 0 u x*F (x,y)
  exact (lintegral_const_mul (gaussianPDF 0 u x) (show Measurable (fun y:ℝ↦F (x,y)) from MF.comp (by fun_prop))).symm
def firstVariance(a b c s:ℝ):ℝ:=s*a*(b+c)/(a+b+c)
def residualVariance(b c s:ℝ):ℝ:=s*b*c/(b+c)
def condSlope(b c:ℝ):ℝ:=c/(b+c)
def pairAction(a b c s:ℝ)(p:ℝ×ℝ):ℝ:=
    (p.1^2/a+(p.2-p.1)^2/b+p.2^2/c)/(2*s)
theorem first_pos{a b c s:ℝ}(A:0<a)(B:0<b)(C:0<c)(S:0<s):
    0<firstVariance a b c s:=by unfold firstVariance;positivity
theorem residual_pos{b c s:ℝ}(B:0<b)(C:0<c)(S:0<s):
    0<residualVariance b c s:=by unfold residualVariance;positivity
theorem pair_action_completed{a b c s:ℝ}(A:0<a)(B:0<b)(C:0<c)(S:0<s)(p:ℝ×ℝ):
    pairAction a b c s p=p.1^2/(2*firstVariance a b c s)+
      (p.2-condSlope b c*p.1)^2/(2*residualVariance b c s):=by
  unfold pairAction firstVariance residualVariance condSlope
  have T:0<a+b+c:=by positivity
  have J:0<b+c:=by positivity
  field_simp [A.ne',B.ne',C.ne',S.ne',T.ne',J.ne'] <;>ring
def v1(a b c s:ℝ):ℝ≥0:=(firstVariance a b c s).toNNReal
def w2(b c s:ℝ):ℝ≥0:=(residualVariance b c s).toNNReal
theorem actual_original_density{a b c s:ℝ}(A:0<a)(B:0<b)(C:0<c)(S:0<s)(p:ℝ×ℝ):
    gaussianPDFReal 0 (v1 a b c s) p.1*
      gaussianPDFReal (condSlope b c*p.1) (w2 b c s) p.2=
    (sqrt (2*π*firstVariance a b c s)*sqrt (2*π*residualVariance b c s))⁻¹*
      exp (-pairAction a b c s p):=by
  have U:=first_pos A B C S
  have V:=residual_pos B C S
  unfold gaussianPDFReal v1 w2
  rw [Real.coe_toNNReal _ U.le,Real.coe_toNNReal _ V.le,sub_zero]
  rw [pair_action_completed A B C S p,neg_add,exp_add,mul_inv]
  simp only [neg_div]
  ring
#print axioms actual_shear_density
#print axioms pair_action_completed
#print axioms actual_original_density
end AdS5CFT4.Localization.SphereBridge
