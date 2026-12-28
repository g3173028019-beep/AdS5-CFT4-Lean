import AdS5CFT4.Localization.JointHermiteGap
import AdS5CFT4.Localization.ConnectedKernel
import AdS5CFT4.Localization.GapExchangeDiagonal
/-! # Measured bilateral Laplace transform of the actual Hermite gap
Exponential tests are unbounded; use the actual tilted polynomial
Gaussian L1 bounds, then the already verified two-body Gaussian map.
The result is exactly direct minus exchange at every finite rank.
-/
noncomputable section
open Real ProbabilityTheory MeasureTheory Finset
namespace AdS5CFT4.Localization.GapRank
open JointHermite HermiteKernel WilsonMultiplicative

def gapTest(t:ℝ)(p:ℝ×ℝ):ℝ:=exp (t*(p.1-p.2))
theorem exponential_admissible(N:ℕ)(t:ℝ):jointAdmissible N (gapTest t):=by
  intro i j k l
  apply (tensor_int i j k l t (-t)).congr
  exact Filter.Eventually.of_forall (fun p↦by
    unfold tensor orbitalTest gapTest orbitalPair
    dsimp only []
    rw [show t*(p.1-p.2)=t*p.1+(-t)*p.2 by ring,exp_add]
    ring)

def laplace(n:ℕ)(t:ℝ):ℝ:=∫z:ℝ,exp (t*z)*(gapPolynomial (n+2)).eval z ∂gaussianReal 0 2

theorem exponential_gap(n:ℕ)(t:ℝ):
    (∫p:ℝ×ℝ,gapTest t p*pairKernel (n+2) p.1 p.2 ∂plane)=laplace n t:=by
  let f:=fun z:ℝ↦ exp (t*z)
  have M:Measurable f:=by unfold f;fun_prop
  have F:=exponential_admissible (n+2) t
  have J:Integrable (reversedTest (n+2) f) ((gaussianReal 0 2).prod (gaussianReal 0 2)):=by
    rw [←gapChart_law]
    apply (integrable_map_measure (reversed_measurable _ f M).aestronglyMeasurable gapChart_measurable.aemeasurable).mpr
    rw [test_pullback]
    exact joint_product_integrable (n+2) _ F
  unfold laplace
  change (∫p:ℝ×ℝ,(fun p:ℝ×ℝ↦f (p.1-p.2)*pairKernel (n+2) p.1 p.2) p ∂plane)=_
  rw [←test_pullback]
  change (∫p,reversedTest (n+2) f (gapChart p) ∂plane)=_
  rw [←integral_map gapChart_measurable.aemeasurable (reversed_measurable _ _ M).aestronglyMeasurable,
    gapChart_law,integral_prod _ J]
  unfold reversedTest
  simp_rw [integral_const_mul,←actual_gap_polynomial]
  rfl

def direct(N:ℕ)(t:ℝ):ℝ:=(∑j∈range N,g j j t/(j.factorial:ℝ))*
    (∑j∈range N,g j j (-t)/(j.factorial:ℝ))

theorem laplace_diagrams(n:ℕ)(t:ℝ):laplace n t=direct (n+2) t-exchange (n+2) t:=by
  rw [←exponential_gap]
  let N:=n+2
  have E:(fun p:ℝ×ℝ↦gapTest t p*pairKernel N p.1 p.2)=
      (fun p:ℝ×ℝ↦∑i∈range N,∑j∈range N,
        (tensor i i j j t (-t) p-tensor i j j i t (-t) p)):=by
    funext p
    rw [←pair_kernel_sum N (gapTest t) p.1 p.2]
    simp only [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold tensor orbitalTest gapTest orbitalPair
    rw [show t*(p.1-p.2)=t*p.1+(-t)*p.2 by ring,exp_add]
    ring
  change (∫p:ℝ×ℝ,gapTest t p*pairKernel N p.1 p.2 ∂plane)=direct N t-exchange N t
  have I(i j:ℕ):Integrable (fun p↦tensor i i j j t (-t) p-tensor i j j i t (-t) p) plane:=
    (tensor_int i i j j t (-t)).sub (tensor_int i j j i t (-t))
  rw [E,integral_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦I i j))]
  simp_rw [integral_finsetSum _ (fun j _↦I _ j)]
  have J(i j:ℕ):(∫p:ℝ×ℝ,tensor i i j j t (-t) p-tensor i j j i t (-t) p ∂plane)=
      (∫p:ℝ×ℝ,tensor i i j j t (-t) p ∂plane)-(∫p:ℝ×ℝ,tensor i j j i t (-t) p ∂plane):=
    integral_sub' (tensor_int i i j j t (-t)) (tensor_int i j j i t (-t))
  simp_rw [J,tensor_integral,sum_sub_distrib]
  unfold direct exchange q
  rw [sum_mul]
  simp_rw [Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hermiteGram_comm j i]
  ring

#print axioms exponential_gap
#print axioms laplace_diagrams
end AdS5CFT4.Localization.GapRank
