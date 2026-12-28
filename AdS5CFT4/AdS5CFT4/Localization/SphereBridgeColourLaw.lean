import AdS5CFT4.Localization.SphereBridgePairArea
import AdS5CFT4.Localization.SphereBridgeChaos
/-! # Genuine product-colour law on normalized bridge slices
Map the actual independent increment measure per real Hermitian
coordinate to the pair of cuts. Equality of one-colour laws
lifts to the full finite product measure, and all polynomial
Hermite expectations are then actual measured pushforwards.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Finset Complex MvPolynomial
open scoped ComplexConjugate Classical
namespace AdS5CFT4.Localization.SphereBridge
open DGWGapGaussian AdS5CFT4.Protected
open SphereGaussianPair (P μ)
variable {ι:Type*}[Fintype ι]
abbrev incrementMeasure(ι:Type*)[Fintype ι](m:ℕ):Measure (ι→cartan m):=
    Measure.pi (fun _:ι↦gaussianCartan m)
def normalizedPair{m:ℕ}(a b:Fin m→ℝ)(z:cartan m):P:=
    (lin (normalize a) z,lin (normalize b) z)
def ouPair(rho c:ℝ)(z:P):P:=(z.1,rho*z.1+c*z.2)
theorem normalizedPair_meas{m:ℕ}(a b:Fin m→ℝ):Measurable (normalizedPair a b):=by unfold normalizedPair lin;fun_prop
theorem ouPair_meas(rho c:ℝ):Measurable (ouPair rho c):=by unfold ouPair;fun_prop
theorem full_pair_law{m:ℕ}(a b:Fin m→ℝ)(A:0<dot a a)(B:0<dot b b)(D:0<1-(corr a b)^2):
    (incrementMeasure ι m).map (fun z:ι→cartan m↦fun e↦normalizedPair a b (z e))=
      (Ensemble ι).map (fun z:ι→P↦fun e↦ouPair (corr a b) (Real.sqrt (1-(corr a b)^2)) (z e)):=by
  letI : ∀e:ι,IsProbabilityMeasure ((gaussianCartan m).map (normalizedPair a b)):=fun e↦
    (Measure.isProbabilityMeasure_map_iff (normalizedPair_meas a b).aemeasurable).mpr inferInstance
  letI : ∀e:ι,IsProbabilityMeasure (μ.map (ouPair (corr a b) (Real.sqrt (1-(corr a b)^2)))):=fun e↦
    (Measure.isProbabilityMeasure_map_iff (ouPair_meas _ _).aemeasurable).mpr inferInstance
  rw [Measure.pi_map_pi (fun _↦(normalizedPair_meas a b).aemeasurable),
    Measure.pi_map_pi (fun _↦(ouPair_meas _ _).aemeasurable)]
  congr 1
  funext e
  exact actual_ou_pair a b A B D
theorem wick_cont(F:MvPolynomial ι ℂ):Continuous (WickReal.wick F):=by
  unfold WickReal.wick WickReal.chaos WickReal.h
  fun_prop
def observed(P Q:MvPolynomial ι ℂ)(z:ι→SphereGaussianPair.P):ℂ:=
    conj (WickReal.wick P (leftSource z))*WickReal.wick Q (fun e↦(z e).2)
theorem observed_cont(P Q:MvPolynomial ι ℂ):Continuous (observed P Q):=by
  unfold observed leftSource
  exact (continuous_conj.comp ((wick_cont P).comp (by fun_prop))).mul ((wick_cont Q).comp (by fun_prop))
theorem measured_bridge_gram{m:ℕ}(a b:Fin m→ℝ)(A:0<dot a a)(B:0<dot b b)(D:0<1-(corr a b)^2)
    (P Q:MvPolynomial ι ℂ):
    (∫z:ι→cartan m,conj (WickReal.wick P (fun e↦lin (normalize a) (z e)))*
      WickReal.wick Q (fun e↦lin (normalize b) (z e)) ∂incrementMeasure ι m)=
      ∑d∈P.support,conj (P.coeff d)*Q.coeff d*((corr a b:ℂ)^(degree d)*(Gaussian.multiplicity d:ℂ)):=by
  let rho:=corr a b
  let c:=Real.sqrt (1-rho^2)
  let f: (ι→cartan m)→(ι→SphereGaussianPair.P):=fun z e↦normalizedPair a b (z e)
  let g: (ι→SphereGaussianPair.P)→(ι→SphereGaussianPair.P):=fun z e↦ouPair rho c (z e)
  have F:Measurable f:=Measurable.of_eval (fun e↦(normalizedPair_meas a b).comp (measurable_pi_apply e))
  have G:Measurable g:=Measurable.of_eval (fun e↦(ouPair_meas rho c).comp (measurable_pi_apply e))
  have M:=full_pair_law (ι:=ι) a b A B D
  have S:rho^2+c^2=1:=by dsimp [c];rw [Real.sq_sqrt D.le];ring
  change (∫z,(observed P Q) (f z) ∂incrementMeasure ι m)=_
  rw [←integral_map F.aemeasurable (observed_cont P Q).aestronglyMeasurable,M,integral_map G.aemeasurable (observed_cont P Q).aestronglyMeasurable]
  exact actual_wick_gram P Q rho c S
#print axioms full_pair_law
#print axioms measured_bridge_gram
end AdS5CFT4.Localization.SphereBridge
