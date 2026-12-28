import AdS5CFT4.Localization.JointHermiteGapPoly
import AdS5CFT4.Localization.DGWThreeMassModes
/-! # Arbitrary finite-rank actual positive Gaussian gap marginal
Use the genuine joint Hermite expectation and genuine unweighted
two-dimensional Gaussian linear law; integrate the polynomial
over the independent center coordinate c. This is the true gap
marginal of the correlated Weyl eigenvalues after weighting,
not a statement that their original eigenvalues are independent.
The exact all-rank mass J insertion follows at every real coupling.
The further all-rank Jacobi B_N identity is not assumed.
-/
noncomputable section
open Real ProbabilityTheory MeasureTheory Finset
open ProbabilityTheory (gaussianReal)
open scoped NNReal
namespace AdS5CFT4.Localization.JointHermite
open DGWGapGaussian WilsonMultiplicative HermiteKernel

def gapChart(p:ℝ×ℝ):ℝ×ℝ:=(p.1-p.2,p.1+p.2)
theorem gapChart_measurable:Measurable gapChart:=by unfold gapChart;fun_prop
theorem gapChart_law:
    (stdGaussian.prod stdGaussian).map gapChart=(gaussianReal 0 2).prod (gaussianReal 0 2):=by
  let E:=MeasurableEquiv.piFinTwo (fun _:Fin 2↦ℝ)
  have P:MeasurePreserving E (gaussianCartan 2) (stdGaussian.prod stdGaussian):=
    measurePreserving_piFinTwo _
  rw [←P.map_eq,Measure.map_map gapChart_measurable E.measurable]
  have H:∑i:Fin 2,(![1,-1]:Fin 2→ℝ) i*(![1,1]:Fin 2→ℝ) i=0:=by norm_num [Fin.sum_univ_two]
  have A:((⟨∑i:Fin 2,(![1,-1]:Fin 2→ℝ) i^2,by positivity⟩):ℝ≥0)=2:=by
    apply NNReal.eq
    change (∑i:Fin 2, (![1,-1]:Fin 2→ℝ) i ^ 2)=2
    norm_num [Fin.sum_univ_two]
  have B:((⟨∑i:Fin 2,(![1,1]:Fin 2→ℝ) i^2,by positivity⟩):ℝ≥0)=2:=by
    apply NNReal.eq
    change (∑i:Fin 2, (![1,1]:Fin 2→ℝ) i ^ 2)=2
    norm_num [Fin.sum_univ_two]
  have J:=lin_pair_map (![1,-1]:Fin 2→ℝ) (![1,1]:Fin 2→ℝ) H
  rw [A,B] at J
  have L:gapChart ∘ E=(fun x:cartan 2↦(lin (![1,-1]) x,lin (![1,1]) x)):=by
    funext x
    simp [gapChart,E,MeasurableEquiv.piFinTwo_apply,lin,Fin.sum_univ_two,sub_eq_add_neg]
  rwa [L]

theorem kernel_measurable(N:ℕ):Measurable (fun p:ℝ×ℝ↦pairKernel N p.1 p.2):=by
  unfold pairKernel kernel basisTerm hfun
  fun_prop

def reversedTest(N:ℕ)(g:ℝ→ℝ)(p:ℝ×ℝ):ℝ:=
  g p.1*pairKernel N ((p.2+p.1)/2) ((p.2-p.1)/2)
theorem test_pullback(N:ℕ)(g:ℝ→ℝ):
    reversedTest N g ∘ gapChart=(fun p:ℝ×ℝ↦g (p.1-p.2)*pairKernel N p.1 p.2):=by
  funext p
  change g (p.1-p.2)*pairKernel N ((p.1+p.2+(p.1-p.2))/2) ((p.1+p.2-(p.1-p.2))/2)=_
  rw [show (p.1+p.2+(p.1-p.2))/2=p.1 by ring,
    show (p.1+p.2-(p.1-p.2))/2=p.2 by ring]
def reverseChart(p:ℝ×ℝ):ℝ×ℝ:=((p.2+p.1)/2,(p.2-p.1)/2)
theorem reverseChart_measurable:Measurable reverseChart:=by unfold reverseChart;fun_prop
theorem reversed_measurable(N:ℕ)(g:ℝ→ℝ)(M:Measurable g):Measurable (reversedTest N g):=by
  have H:Measurable ((fun p:ℝ×ℝ↦pairKernel N p.1 p.2) ∘ reverseChart):=
    Measurable.comp (kernel_measurable N) reverseChart_measurable
  have G:Measurable (g ∘ Prod.fst (α:=ℝ) (β:=ℝ)):=M.comp measurable_fst
  rw [show reversedTest N g=(g ∘ Prod.fst)*( (fun p:ℝ×ℝ↦pairKernel N p.1 p.2) ∘ reverseChart) from rfl]
  exact G.mul H

theorem measured_gap(n:ℕ)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0 ≤ C)
    (D:∀z,|g z|≤C*(1+z^2)):
    observed n (fun p↦g (p.1-p.2))=∫z:ℝ,g z*(gapPolynomial (n+2)).eval z ∂gaussianReal 0 2:=by
  have F:=gap_admissible (n+2) g M C0 D
  have J:Integrable (reversedTest (n+2) g) ((gaussianReal 0 2).prod (gaussianReal 0 2)):=by
    rw [←gapChart_law]
    apply (integrable_map_measure (reversed_measurable _ g M).aestronglyMeasurable gapChart_measurable.aemeasurable).mpr
    rw [test_pullback]
    exact joint_product_integrable (n+2) _ F
  rw [actual_joint_observed n _ F,←test_pullback]
  change (∫p,reversedTest (n+2) g (gapChart p) ∂stdGaussian.prod stdGaussian)=_
  rw [←integral_map gapChart_measurable.aemeasurable (reversed_measurable _ _ M).aestronglyMeasurable,
    gapChart_law,integral_prod _ J]
  unfold reversedTest
  simp_rw [integral_const_mul,←actual_gap_polynomial]
theorem gap_integrable(n:ℕ)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0 ≤ C)
    (D:∀z,|g z|≤C*(1+z^2)):
    Integrable (fun z:ℝ↦g z*(gapPolynomial (n+2)).eval z) (gaussianReal 0 2):=by
  have F:=gap_admissible (n+2) g M C0 D
  have J:Integrable (reversedTest (n+2) g) ((gaussianReal 0 2).prod (gaussianReal 0 2)):=by
    rw [←gapChart_law]
    apply (integrable_map_measure (reversed_measurable _ g M).aestronglyMeasurable gapChart_measurable.aemeasurable).mpr
    rw [test_pullback]
    exact joint_product_integrable (n+2) _ F
  have HF:=J.integral_prod_left
  apply HF.congr
  exact Filter.Eventually.of_forall (fun z↦by
    change (∫c:ℝ,g z*pairKernel (n+2) ((c+z)/2) ((c-z)/2) ∂gaussianReal 0 2)=g z*(gapPolynomial (n+2)).eval z
    rw [integral_const_mul,actual_gap_polynomial])

open MassKernel MassLaplacianKernel
def measuredJ(n:ℕ)(s:ℝ):ℝ:=
  (∫x:cartan (n+2),∑i:Fin (n+2),∑j:Fin (n+2),J (s*(x i-x j)) ∂weylMeasure (n+2))/partition (n+2)
theorem actual_mass_gap(n:ℕ)(s:ℝ):
    measuredJ n s=∫z:ℝ,J (s*z)*(gapPolynomial (n+2)).eval z ∂gaussianReal 0 2:=by
  let g:=fun z:ℝ↦J (s*z)
  have M:Measurable g:=DGWThreeGap.J_measurable.comp (by fun_prop)
  have P:0 ≤ MassKernel.moment 3:=tsum_nonneg (fun j↦by have H:=p_pos j;positivity)
  let C:=3*s^2*MassKernel.moment 3
  have C0:0 ≤ C:=by unfold C;positivity
  have D:∀z:ℝ,|g z|≤C*(1+z^2):=by
    intro z
    calc |g z|≤C*z^2:=by unfold g C;convert DGWThreeGap.J_abs (s*z) using 1 <;>ring
         _≤_:=by nlinarith
  rw [←measured_gap n g M C0 D]
  unfold measuredJ observed
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x↦by
    change (∑i:Fin (n+2),∑j:Fin (n+2),J (s*(x i-x j)))=
      ∑j:Fin (n+2),∑l:Fin (n+1),(fun p:ℝ×ℝ↦g (p.1-p.2)) (x j,x (j.succAbove l))
    rw [ordered_observation n (fun p↦g (p.1-p.2)) x]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases H:i=j
    · subst j;simp [g,DGWThreeGap.J_zero]
    · simp [H,g])
#print axioms gapChart_law
#print axioms measured_gap
#print axioms gap_integrable
#print axioms actual_mass_gap
end AdS5CFT4.Localization.JointHermite
