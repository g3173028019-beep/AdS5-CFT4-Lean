import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.UniformSpace.HeineCantor

/-! True parameter continuity of a compact physical contour,
from joint continuity and Heine-Cantor, used for the finite
coupling symmetric Gamma convolution. -/
noncomputable section
namespace AdS5CFT4.Perturbative
open Complex Set Metric Filter
open scoped Topology

theorem compact_circle_modulus(f:ℂ→ℂ→ℂ)(x:ℂ)(r:ℝ)(R:0<r)
    (H:ContinuousOn (fun p:ℂ × ℂ=>f p.1 p.2) (closedBall x r ×ˢ sphere 0 1))
    (ε:ℝ)(E:0<ε):
    ∃δ:ℝ,0<δ ∧ ∀u:ℂ,dist u x<δ → ∀w∈sphere (0:ℂ) 1,dist (f u w) (f x w)<ε:=by
  have J:IsCompact (closedBall x r ×ˢ sphere (0:ℂ) 1):=(isCompact_closedBall x r).prod (isCompact_sphere 0 1)
  have A:=J.uniformContinuousOn_of_continuous H
  obtain ⟨δ,D,B⟩:=Metric.uniformContinuousOn_iff.mp A ε E
  refine ⟨min δ r,lt_min D R,?_⟩
  intro u U w W
  have U1:dist u x<δ:=(lt_min_iff.mp U).1
  have U2:u∈closedBall x r:=Metric.mem_closedBall.mpr (lt_min_iff.mp U).2.le
  have X:x∈closedBall x r:=by simpa using R.le
  have P:(u,w)∈closedBall x r ×ˢ sphere (0:ℂ) 1:=⟨U2,W⟩
  have Q:(x,w)∈closedBall x r ×ˢ sphere (0:ℂ) 1:=⟨X,W⟩
  have E':dist (u,w) (x,w)<δ:=by rw [dist_prod_same_right];exact U1
  exact B _ P _ Q E'

theorem compact_circle_uniform(f:ℂ→ℂ→ℂ)(x:ℂ)(r:ℝ)(R:0<r)
    (H:ContinuousOn (fun p:ℂ × ℂ=>f p.1 p.2) (closedBall x r ×ˢ sphere 0 1)):
    TendstoUniformlyOn f (f x) (𝓝 x) (sphere 0 1):=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε E
  obtain ⟨δ,D,B⟩:=compact_circle_modulus f x r R H ε E
  filter_upwards [Metric.ball_mem_nhds x D] with u U
  intro w W;rw [dist_comm];exact B u (Metric.mem_ball.mp U) w W

theorem compact_circle_param_continuous(f:ℂ→ℂ→ℂ)(x:ℂ)(r:ℝ)(R:0<r)
    (H:ContinuousOn (fun p:ℂ × ℂ=>f p.1 p.2) (closedBall x r ×ˢ sphere 0 1)):
    ContinuousAt (fun u=>∮ w in C(0,1),f u w) x:=by
  have A:∀ᶠ u in 𝓝 x,ContinuousOn (f u) (sphere 0 1):=by
    filter_upwards [Metric.ball_mem_nhds x R] with u U
    have M:MapsTo (fun w:ℂ=>(u,w)) (sphere 0 1) (closedBall x r ×ˢ sphere 0 1):=
      fun w W=>⟨ball_subset_closedBall U,W⟩
    exact H.comp (continuous_const.prodMk continuous_id).continuousOn M
  exact (compact_circle_uniform f x r R H).tendsto_circleIntegral_of_continuousOn zero_le_one A

#print axioms compact_circle_param_continuous
end AdS5CFT4.Perturbative
