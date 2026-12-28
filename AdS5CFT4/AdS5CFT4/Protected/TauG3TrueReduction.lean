import AdS5CFT4.Protected.TauG3ChartReduction
/-! The measured global angular density is exactly the original
full local ten-dimensional product G3 cubic contraction in the
physical chart, including both genuine exterior derivatives.
The previous compact global sphere integral is therefore an
actual harmonic reduction of the selected local vertex. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open Complex
open scoped Classical ComplexConjugate
def fullDensity(L:ℝ)(x:ProductChart)(B C:Field)(Y Z:Chart→ℂ):ℂ:=
 (((aScale L x.1)^5:ℝ):ℂ)*metricBilinear (aScale L x.1) (sScale L x.2)
   (fun I J=>d10 (productField 2 0 B (yField Y)) x I J)
   (fun I J=>d10 (productField 2 0 C (yField Z)) x I J)

def globalDensity(L:ℝ)(x:Chart)(B C:Field)(n:ℕ)(same:Bool)(s:RoundFive.S):ℂ:=
 bilinear (aScale L x) 3 (d5 B x) (d5 C x)*(if same then sameScalar (n+1) s else oppScalar (n+1) s)+
 bilinear (aScale L x) 2 (B x) (C x)/(L:ℂ)^2*(if same then sameGrad (n+1) s else oppGrad (n+1) s)

theorem actual_same_reduction{L:ℝ}(hL:0<L)(n:ℕ)(x:ProductChart)(B C:Field)
 (hB:smoothAt B x.1)(hC:smoothAt C x.1):
 fullDensity L x B C (selectedY (n+1)) (selectedY (n+1))=
 globalDensity L x.1 B C n true (stereoPoint x.2):=by
 unfold fullDensity globalDensity
 have S:DifferentiableAt ℝ (selectedY (n+1)) x.2:=smooth_term _ _ _
 rw [actual_external_bilinear L B C _ _ x hB hC S S,sphere_zero_pair,actual_same_metric hL]
 simp only [if_true,sameScalar,selected_global_read]
 ring

theorem actual_opp_reduction{L:ℝ}(hL:0<L)(n:ℕ)(x:ProductChart)(B C:Field)
 (hB:smoothAt B x.1)(hC:smoothAt C x.1):
 fullDensity L x B C (selectedY (n+1)) (fun y=>conj (selectedY (n+1) y))=
 globalDensity L x.1 B C n false (stereoPoint x.2):=by
 have S:DifferentiableAt ℝ (selectedY (n+1)) x.2:=smooth_term _ _ _
 have T:DifferentiableAt ℝ (fun y=>conj (selectedY (n+1) y)) x.2:=Complex.conjCLE.differentiableAt.comp _ S
 unfold fullDensity globalDensity
 rw [actual_external_bilinear L B C _ _ x hB hC S T,sphere_zero_pair,actual_opp_metric hL]
 simp only [Bool.false_eq_true,ite_false,oppScalar,selected_global_read]
 ring

#print axioms actual_same_reduction
#print axioms actual_opp_reduction
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
