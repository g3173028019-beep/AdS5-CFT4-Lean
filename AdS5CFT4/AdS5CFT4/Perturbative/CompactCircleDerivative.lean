import AdS5CFT4.Perturbative.CompactCircleParameter
import Mathlib.Analysis.Calculus.ParametricCircleIntegral

/-! Genuine complex differentiation of a physical compact
circle integral, from continuous density/derivative and
the actual uniform compact majorant. -/
noncomputable section
namespace AdS5CFT4.Perturbative
open Complex Set Metric MeasureTheory Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

theorem compact_circle_fixed_cont(f:ℂ→ℂ→ℂ)(x:ℂ)(r:ℝ)
    (H:ContinuousOn (fun p:ℂ × ℂ=>f p.1 p.2) (closedBall x r ×ˢ sphere 0 1))
    (u:ℂ)(U:u∈closedBall x r):ContinuousOn (f u) (sphere 0 1):=by
  have M:MapsTo (fun w:ℂ=>(u,w)) (sphere 0 1) (closedBall x r ×ˢ sphere 0 1):=
    fun w W=>⟨U,W⟩
  have A:ContinuousOn (fun w:ℂ=>(u,w)) (sphere 0 1):=
    (show Continuous (fun w:ℂ=>(u,w)) by fun_prop).continuousOn
  exact H.comp A M

theorem compact_circle_param_hasDerivAt(f f':ℂ→ℂ→ℂ)(x:ℂ)(r:ℝ)(R:0<r)
    (H:ContinuousOn (fun p:ℂ × ℂ=>f p.1 p.2) (closedBall x r ×ˢ sphere 0 1))
    (H':ContinuousOn (fun p:ℂ × ℂ=>f' p.1 p.2) (closedBall x r ×ˢ sphere 0 1))
    (D:∀u∈ball x r,∀w∈sphere (0:ℂ) 1,HasDerivAt (fun v=>f v w) (f' u w) u):
    HasDerivAt (fun u=>∮ w in C(0,1),f u w) (∮ w in C(0,1),f' x w) x:=by
  have J:IsCompact (closedBall x r ×ˢ sphere (0:ℂ) 1):=
    (isCompact_closedBall x r).prod (isCompact_sphere 0 1)
  obtain ⟨M,B⟩:=J.exists_bound_of_continuousOn H'
  have X:x∈closedBall x r:=by simpa using R.le
  have I:CircleIntegrable (f x) (0:ℂ) 1:=(compact_circle_fixed_cont f x r H x X).circleIntegrable zero_le_one
  have I':CircleIntegrable (f' x) (0:ℂ) 1:=(compact_circle_fixed_cont f' x r H' x X).circleIntegrable zero_le_one
  have A:∀ᶠ u in 𝓝 x,AEStronglyMeasurable (fun θ:ℝ=>f u (circleMap 0 1 θ))
      (volume.restrict (Ι 0 (2*Real.pi))) :=by
    filter_upwards [ball_mem_nhds x R] with u U
    have K:CircleIntegrable (f u) (0:ℂ) 1:=
      (compact_circle_fixed_cont f x r H u (ball_subset_closedBall U)).circleIntegrable zero_le_one
    simpa [uIoc_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)] using K.aestronglyMeasurable
  have A':AEStronglyMeasurable (fun θ:ℝ=>f' x (circleMap 0 1 θ))
      (volume.restrict (Ι 0 (2*Real.pi))):=by
    simpa [uIoc_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)] using I'.aestronglyMeasurable
  have cap:∀w∈sphere (0:ℂ) |(1:ℝ)|,∀u∈ball x r,‖f' u w‖≤M:=by
    intro w W u U
    exact B (u,w) ⟨ball_subset_closedBall U,by simpa using W⟩
  exact (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
      (F:=f) (F':=f') (c:=0) (R:=1) (bound:=fun _=>M)
      (ball_mem_nhds x R) A I A' cap (circleIntegrable_const M 0 1)
      (fun w W u U=>D u U w (by simpa using W))).2

#print axioms compact_circle_param_hasDerivAt
end AdS5CFT4.Perturbative
