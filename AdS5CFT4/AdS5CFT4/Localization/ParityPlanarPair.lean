import AdS5CFT4.Localization.ParityPlanarProbability
import AdS5CFT4.Localization.SelectedExchangeMass
import AdS5CFT4.Localization.MassStrongPlanar
/-! Actual selected two-color planar correlator for a fixed real
Barnes source. Product weak convergence of the measured one-body
laws determines the direct part, while the independent exact
exchange-mass estimate controls the truly correlated finite-rank
pair by C/N. No finite-rank independence or eigenvalue cutoff. -/
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open OrientifoldWilson MassStrong MassLaplacianKernel
def jBound:ℝ:=193+3*MassKernel.moment 3
lemma jBound_nonneg:0≤jBound:=(abs_nonneg (J 0)).trans (J_uniform_bound 0)
def planarTest(u:ℝ)(p:ℝ×ℝ):ℝ:=J (u*(p.1-p.2))
lemma planarTest_cont(u:ℝ):Continuous (planarTest u):=JointHermite.J_continuous.comp (by fun_prop)
lemma planarTest_bound(u:ℝ)(p:ℝ×ℝ):|planarTest u p|≤jBound:=J_uniform_bound _
def BCF(u:ℝ):BoundedContinuousFunction (ℝ×ℝ) ℝ:=
  BoundedContinuousFunction.mkOfBound ⟨planarTest u,planarTest_cont u⟩ (2*jBound) (by
    intro p q
    rw [Real.dist_eq]
    change |planarTest u p-planarTest u q|≤2*jBound
    exact (abs_sub _ _).trans (by linarith [planarTest_bound u p,planarTest_bound u q]))
def scaledPairTest(n:ℕ)(u:ℝ)(p:ℝ×ℝ):ℝ:=
  planarTest u (scaleMap n p.1,scaleMap n p.2)
lemma scaledPairTest_meas(n:ℕ)(u:ℝ):Measurable (scaledPairTest n u):=
  (planarTest_cont u).measurable.comp ((scaleMap_meas n).comp measurable_fst |>.prodMk ((scaleMap_meas n).comp measurable_snd))
lemma scaledPairTest_bound(n:ℕ)(u:ℝ)(p:ℝ×ℝ):|scaledPairTest n u p|≤jBound:=planarTest_bound _ _
def directMean(n e:ℕ)(u:ℝ):ℝ:=
  (∫p:ℝ×ℝ,scaledPairTest n u p*directDensity (chosen e (n+2)) p ∂stdGaussian.prod stdGaussian)/(n+2:ℝ)^2
def pairMean(n e:ℕ)(u:ℝ):ℝ:=
  (∫p:ℝ×ℝ,scaledPairTest n u p*pair (chosen e (n+2)) p.1 p.2 ∂stdGaussian.prod stdGaussian)/(n+2:ℝ)^2
lemma direct_mean_actual(n e:ℕ)(u:ℝ):
    (∫p:ℝ×ℝ,BCF u p ∂((scaledProbability n e).prod (scaledProbability n e):Measure (ℝ×ℝ)))=directMean n e u:=
  pair_law_actual n e (BCF u) (BCF u).continuous.measurable
lemma directMean_limit(e:ℕ)(E:e≤1)(u:ℝ):
    Tendsto (fun n:ℕ↦directMean n e u) atTop (𝓝 (PlanarGap.average (fun z↦J (u*z)))):=by
  have H:=(ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (actual_product_limit e E)) (BCF u)
  simp_rw [direct_mean_actual] at H
  exact H
lemma pair_close(n e:ℕ)(u:ℝ):|pairMean n e u-directMean n e u|≤jBound/(n+2:ℝ):=
  exchange_small n (chosen e (n+2)) (chosen_injective _ _) (scaledPairTest n u)
    (scaledPairTest_meas _ _) jBound_nonneg (scaledPairTest_bound _ _)
lemma inverse_rank_limit(c:ℝ):Tendsto (fun n:ℕ↦c/(n+2:ℝ)) atTop (𝓝 0):=by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).const_mul c
theorem pairMean_limit(e:ℕ)(E:e≤1)(u:ℝ):
    Tendsto (fun n:ℕ↦pairMean n e u) atTop (𝓝 (PlanarGap.average (fun z↦J (u*z)))):=by
  have L:=inverse_rank_limit jBound
  have H:Tendsto (fun n:ℕ↦pairMean n e u-directMean n e u) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' L.neg L
      (Filter.Eventually.of_forall (fun n↦(abs_le.mp (pair_close n e u)).1))
      (Filter.Eventually.of_forall (fun n↦(abs_le.mp (pair_close n e u)).2))
  simpa only [sub_add_cancel,zero_add] using H.add (directMean_limit e E u)
#print axioms pairMean_limit
end AdS5CFT4.Localization.SelectedJoint
