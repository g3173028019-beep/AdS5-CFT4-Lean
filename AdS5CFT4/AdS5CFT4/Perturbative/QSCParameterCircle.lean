import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Actual compact-family continuity of the complex Cauchy
contour. Parameters vary on an arbitrary compact set,
not just a scalar variable. This will control the finite
asymptotic recursion of the physical mixed Q. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Transfer
open Complex Set Filter Metric
open scoped Topology

variable {E:Type*} [PseudoMetricSpace E]

theorem param_circle_uniform {K:Set E}(hK:IsCompact K)
    (f:E→ℂ→ℂ)(R:ℝ)(H:ContinuousOn (fun p:E × ℂ => f p.1 p.2) (K ×ˢ sphere 0 R))
    (x:E)(X:x∈K):
    TendstoUniformlyOn f (f x) (𝓝[K] x) (sphere 0 R):=by
  have A:=(hK.prod (isCompact_sphere (0:ℂ) R)).uniformContinuousOn_of_continuous H
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε ε0
  obtain ⟨δ,D,B⟩:=Metric.uniformContinuousOn_iff.mp A ε ε0
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x D)] with u U V
  intro w W
  have W1:(u,w)∈K ×ˢ sphere (0:ℂ) R:=⟨U,W⟩
  have W2:(x,w)∈K ×ˢ sphere (0:ℂ) R:=⟨X,W⟩
  have d:dist (u,w) (x,w)<δ:=by rw [dist_prod_same_right];exact V
  rw [dist_comm]
  exact B _ W1 _ W2 d

theorem compact_circle_param_on {K:Set E}(hK:IsCompact K)
    (f:E→ℂ→ℂ)(R:ℝ)(R0:0≤R)
    (H:ContinuousOn (fun p:E × ℂ => f p.1 p.2) (K ×ˢ sphere 0 R)):
    ContinuousOn (fun x:E => ∮ w in C(0,R),f x w) K:=by
  intro x X
  have T:∀ᶠ u in 𝓝[K] x,ContinuousOn (f u) (sphere 0 R):=by
    filter_upwards [self_mem_nhdsWithin] with u U
    exact H.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w W => ⟨U,W⟩)
  exact (param_circle_uniform hK f R H x X).tendsto_circleIntegral_of_continuousOn R0 T

#print axioms compact_circle_param_on
end AdS5CFT4.Perturbative.QSC.Transfer
