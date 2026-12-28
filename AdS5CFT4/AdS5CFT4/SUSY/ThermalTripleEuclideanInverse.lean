import AdS5CFT4.SUSY.ThermalTripleEuclideanTrace
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
/-! Exact two-variable Euclidean-to-real-time uniqueness for the actual
thermal ordered three-point correlator. Two applications of the
one-variable identity theorem suffice, under the independently proved
separate complex-time holomorphy. Together with literal double-frequency
Cesàro inversion this recovers the complex aggregate triple spectrum,
not individual matrix entries or numerical continuation stability. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open Real Complex Filter Set Metric
open scoped Topology

lemma strip_mono{a b:ℝ}(A:a≤b):tubeStrip a⊆tubeStrip b:=by
  intro z hz
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

lemma zero_strip(η:ℝ)(h:0<η):(0:ℂ)∈tubeStrip η:=by
  change -η<(0:ℂ).im ∧ (0:ℂ).im<η
  simp [h]

lemma imaginary_nearby(η ε:ℝ)(H:0<η)(E:0<ε):
    ∃s:ℝ,0<s∧s<η∧euclidean s≠0∧dist (euclidean s) 0<ε:=by
  let s:=min η ε/2
  have S:0<s:=by dsimp [s];positivity
  have N:s<η:=by dsimp [s];linarith [min_le_left η ε]
  refine ⟨s,S,N,?_,?_⟩
  · intro J
    have W:=congrArg Complex.im J
    rw [euclidean_im,Complex.zero_im] at W
    linarith
  · rw [dist_zero_right,euclidean,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg S.le,one_mul]
    dsimp [s]
    linarith [min_le_right η ε]

theorem actual_strip_identity(η:ℝ)(H:0<η)(F G:ℂ→ℂ)
    (hF:DifferentiableOn ℂ F (tubeStrip η))(hG:DifferentiableOn ℂ G (tubeStrip η))
    (E:∀s:ℝ,0<s→s<η→F (euclidean s)=G (euclidean s)):
    EqOn F G (tubeStrip η):=by
  have A:=hF.analyticOnNhd (strip_open η)
  have B:=hG.analyticOnNhd (strip_open η)
  apply A.eqOn_of_preconnected_of_mem_closure B (strip_convex η).isPreconnected (zero_strip η H)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s,S,L,N,J⟩:=imaginary_nearby η ε H hε
  exact ⟨euclidean s,⟨E s S L,N⟩,by rwa [dist_comm]⟩

theorem actual_two_euclidean_unique(d e:AnalyticData)(η:ℝ)(H:0<η)
    (D:η≤margin d)(G:η≤margin e)
    (E:∀x y:ℝ,0<x→x<η→0<y→y<η→
      complexCorrelation d.base (euclidean x) (euclidean y)=
      complexCorrelation e.base (euclidean x) (euclidean y)):
    ∀z w:ℂ,z∈tubeStrip η→w∈tubeStrip η→
      complexCorrelation d.base z w=complexCorrelation e.base z w:=by
  have A(y:ℝ)(Y:0<y)(L:y<η):EqOn
      (fun z=>complexCorrelation d.base z (euclidean y))
      (fun z=>complexCorrelation e.base z (euclidean y)) (tubeStrip η):=by
    have W:euclidean y∈tubeStrip η:=euclidean_strip η y (by rwa [abs_of_pos Y])
    apply actual_strip_identity η H
    · intro z hz
      exact (actual_separate_holomorphic d z (euclidean y)
        (strip_mono D hz) (strip_mono D W)).1.differentiableAt.differentiableWithinAt
    · intro z hz
      exact (actual_separate_holomorphic e z (euclidean y)
        (strip_mono G hz) (strip_mono G W)).1.differentiableAt.differentiableWithinAt
    · intro x X L'
      exact E x y X L' Y L
  intro z w hz hw
  apply actual_strip_identity η H (complexCorrelation d.base z) (complexCorrelation e.base z) _ _ _ hw
  · intro w hw
    exact (actual_separate_holomorphic d z w (strip_mono D hz)
      (strip_mono D hw)).2.differentiableAt.differentiableWithinAt
  · intro w hw
    exact (actual_separate_holomorphic e z w (strip_mono G hz)
      (strip_mono G hw)).2.differentiableAt.differentiableWithinAt
  · intro y Y L
    exact A y Y L hz

lemma real_strip(η t:ℝ)(H:0<η):(t:ℂ)∈tubeStrip η:=by
  change -η<(t:ℂ).im ∧ (t:ℂ).im<η
  simp [H]

theorem actual_two_euclidean_gap_inverse(d e:AnalyticData)(η:ℝ)(H:0<η)
    (D:η≤margin d)(G:η≤margin e)(B:d.base.beta=e.base.beta)
    (E:∀x y:ℝ,0<x→x<η→0<y→y<η→
      complexCorrelation d.base (euclidean x) (euclidean y)=
      complexCorrelation e.base (euclidean x) (euclidean y)):
    correlator d.base=correlator e.base ∧
      spectralWeight d.base=spectralWeight e.base ∧
      rawSpectralWeight d.base=rawSpectralWeight e.base:=by
  have F:correlator d.base=correlator e.base:=by
    funext t u
    rw [←actual_real_correlation,←actual_real_correlation]
    exact actual_two_euclidean_unique d e η H D G E t u (real_strip η t H) (real_strip η u H)
  have Q(ν μ:ℝ):doubleAverage d.base ν μ=doubleAverage e.base ν μ:=by
    funext T
    simp [doubleAverage,shiftedCorrelation,F]
  have M:spectralWeight d.base=spectralWeight e.base:=by
    funext ν μ
    have L:=actual_double_frequency_weight d.base ν μ
    rw [Q ν μ] at L
    exact tendsto_nhds_unique L (actual_double_frequency_weight e.base ν μ)
  refine ⟨F,M,?_⟩
  funext ν μ
  rw [actual_raw_fiber_read,actual_raw_fiber_read,B,M]

#print axioms actual_strip_identity
#print axioms actual_two_euclidean_unique
#print axioms actual_two_euclidean_gap_inverse
end AdS5CFT4.SUSY.ThermalTriple
