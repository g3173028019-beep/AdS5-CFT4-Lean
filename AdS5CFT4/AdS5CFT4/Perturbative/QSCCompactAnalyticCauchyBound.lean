import AdS5CFT4.Perturbative.QSCNormalizedFamilyContinuous
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.MetricSpace.Thickening

/-! Compact joint analytic parameter families have a genuine
COMMON Lipschitz bound on a compact complex root set.
Use a uniform thickening inside the true open analytic domain,
compact joint norm bound, and measured Cauchy derivative estimate,
rather than assuming separate per-trial Hölder constants uniform. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem compact_family_uniform_lipschitz(K U:Set ℂ)(KC:IsCompact K)(UO:IsOpen U)(KU:K⊆U)
    (F:E→ℂ→Mat4)(C : ContinuousOn (fun p : E × ℂ => F p.1 p.2) (univ ×ˢ U))
    (D:∀p z,z∈U→DifferentiableAt ℂ (F p) z):
    ∃M:ℝ,0≤M∧∀p: E,∀x∈K,∀y∈K,‖F p y-F p x‖≤M*‖y-x‖:=by
  obtain ⟨r,r0,R⟩:=KC.exists_cthickening_subset_open UO KU
  have K0:IsCompact (univ ×ˢ cthickening r K:Set (E × ℂ)):=isCompact_univ.prod KC.cthickening
  obtain ⟨B,Bnd⟩:=K0.exists_bound_of_continuousOn (C.mono (fun p P=>⟨mem_univ _,R P.2⟩))
  let A:=max B 1
  have A0:0≤A:=le_trans (by norm_num:0≤(1:ℝ)) (le_max_right _ _)
  let M:=4*A/r
  refine ⟨M,by unfold M;positivity,?_⟩
  intro p x X y Y
  have CB:closedBall x r⊆cthickening r K:=closedBall_subset_cthickening X r
  have BB(z:ℂ)(Z:z∈cthickening r K):‖F p z‖≤A:=(Bnd (p,z) ⟨mem_univ _,Z⟩).trans (le_max_left _ _)
  have P:0<r/2:=by positivity
  by_cases L:‖y-x‖<r/2
  · have D1(z:ℂ)(Z:z∈ball x (r/2)):DifferentiableAt ℂ (F p) z:=
      D p z (R (CB (mem_closedBall.mpr ((mem_ball.mp Z).le.trans (by linarith)))))
    have DD(z:ℂ)(Z:z∈ball x (r/2)):‖deriv (F p) z‖≤M:=by
      have S:closedBall z (r/2)⊆cthickening r K:=by
        intro w W
        apply CB
        apply mem_closedBall.mpr
        exact (dist_triangle w z x).trans (by linarith [mem_closedBall.mp W,mem_ball.mp Z])
      have FD:DifferentiableOn ℂ (F p) U:=fun z Z=>(D p z Z).differentiableWithinAt
      have FD0:DiffContOnCl ℂ (F p) (ball z (r/2)):=FD.diffContOnCl_ball (S.trans R)
      have B0:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le P FD0
        (fun w W=>BB w (S (sphere_subset_closedBall W)))
      exact B0.trans (by unfold M;rw [div_le_div_iff₀ P r0];nlinarith [mul_nonneg A0 r0.le])
    exact Convex.norm_image_sub_le_of_norm_deriv_le D1 DD (convex_ball x (r/2)) (mem_ball_self P)
      (by simpa [mem_ball,dist_eq_norm] using L)
  · have X0:x∈cthickening r K:=CB (mem_closedBall_self r0.le)
    have Y0:y∈cthickening r K:=closedBall_subset_cthickening Y r (mem_closedBall_self r0.le)
    calc
      _≤‖F p y‖+‖F p x‖:=norm_sub_le _ _
      _≤2*A:=by linarith [BB x X0,BB y Y0]
      _≤M*‖y-x‖:=by
        unfold M
        rw [div_mul_eq_mul_div,le_div_iff₀ r0]
        have E:=mul_le_mul_of_nonneg_left (le_of_not_gt L) (by positivity:0≤4*A)
        calc
          2*A*r=4*A*(r/2):=by ring
          _≤_:=E

#print axioms compact_family_uniform_lipschitz
end AdS5CFT4.Perturbative.QSC.MixedQ
