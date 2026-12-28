import AdS5CFT4.Perturbative.QSCFamilyFiniteWedge

/-! Uniform holomorphic convergence of the literal finite-height
wedge in a neighborhood of the physical root circle implies
convergence in a stronger Lipschitz seminorm on the circle, by
a true Cauchy estimate on the analytic ERROR. This is what makes
finite-height physical PV evaluation stable. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem analytic_thickening_lipschitz(K U:Set ℂ)(r A:ℝ)(r0:0<r)(A0:0≤A)
    (R:cthickening r K⊆U)(F:ℂ→Mat4)
    (D:∀z∈U,DifferentiableAt ℂ F z)(B:∀z∈cthickening r K,‖F z‖≤A)
    {x y:ℂ}(X:x∈K)(Y:y∈K):
    ‖F y-F x‖≤(4*A/r)*‖y-x‖:=by
  have CB:closedBall x r⊆cthickening r K:=closedBall_subset_cthickening X r
  have P:0<r/2:=by positivity
  by_cases L:‖y-x‖<r/2
  · have D1(z:ℂ)(Z:z∈ball x (r/2)):DifferentiableAt ℂ F z:=
      D z (R (CB (mem_closedBall.mpr ((mem_ball.mp Z).le.trans (by linarith)))))
    have DD(z:ℂ)(Z:z∈ball x (r/2)):‖deriv F z‖≤4*A/r:=by
      have S:closedBall z (r/2)⊆cthickening r K:=by
        intro w W
        apply CB
        exact mem_closedBall.mpr ((dist_triangle w z x).trans (by linarith [mem_closedBall.mp W,mem_ball.mp Z]))
      have FD:DifferentiableOn ℂ F U:=fun z Z=>(D z Z).differentiableWithinAt
      have FD0:DiffContOnCl ℂ F (ball z (r/2)):=FD.diffContOnCl_ball (S.trans R)
      have B0:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le P FD0
        (fun w W=>B w (S (sphere_subset_closedBall W)))
      exact B0.trans (by rw [div_le_div_iff₀ P r0];nlinarith [mul_nonneg A0 r0.le])
    exact Convex.norm_image_sub_le_of_norm_deriv_le D1 DD (convex_ball x (r/2)) (mem_ball_self P)
      (by simpa [mem_ball,dist_eq_norm] using L)
  · have X0:x∈cthickening r K:=CB (mem_closedBall_self r0.le)
    have Y0:y∈cthickening r K:=closedBall_subset_cthickening Y r (mem_closedBall_self r0.le)
    calc
      _≤‖F y‖+‖F x‖:=norm_sub_le _ _
      _≤2*A:=by linarith [B x X0,B y Y0]
      _≤(4*A/r)*‖y-x‖:=by
        rw [div_mul_eq_mul_div,le_div_iff₀ r0]
        have E0:=mul_le_mul_of_nonneg_left (le_of_not_gt L) (by positivity:0≤4*A)
        calc
          2*A*r=4*A*(r/2):=by ring
          _≤_:=E0

theorem BuiltAnalyticTrials.wedgeError_lipschitz {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(ε:ℝ)(E0:0<ε):
    ∀ᶠn:ℕ in atTop,∀p:E,∀x∈unitRootCircle,∀y∈unitRootCircle,
      ‖(B.wedgeFinite g n p y-B.normalizedWedge g p y)-
        (B.wedgeFinite g n p x-B.normalizedWedge g p x)‖≤ε*‖y-x‖:=by
  let U:=pairedRootDomain g T.radius
  have KC:IsCompact unitRootCircle:=isCompact_sphere _ _
  obtain ⟨r,r0,R⟩:=KC.exists_cthickening_subset_open (paired_root_domain_open g T.radius)
    (paired_root_domain_circle g T.radius G T.radiusOne)
  let K:Set (E × ℂ):=univ ×ˢ cthickening r unitRootCircle
  have K0:IsCompact K:=isCompact_univ.prod KC.cthickening
  have C:=B.wedgeFinite_uniform g K K0 (fun q Q=>⟨mem_univ _,R Q.2⟩)
  rw [Metric.tendstoUniformlyOn_iff] at C
  have P:0<ε*r/4:=by positivity
  filter_upwards [C (ε*r/4) P] with n N p x X y Y
  let F:ℂ→Mat4:=fun z=>B.wedgeFinite g n p z-B.normalizedWedge g p z
  have D(z:ℂ)(Z:z∈U):DifferentiableAt ℂ F z:=
    (B.wedgeFinite_diff g n p z Z).sub (B.normalizedWedge_diff g p z Z)
  have L(z:ℂ)(Z:z∈cthickening r unitRootCircle):‖F z‖≤ε*r/4:=by
    have J:=N (p,z) ⟨mem_univ _,Z⟩
    rw [dist_eq_norm,norm_sub_rev] at J
    exact J.le
  have H:=analytic_thickening_lipschitz unitRootCircle U r (ε*r/4) r0 P.le R F D L X Y
  simpa only [show 4*(ε*r/4)/r=ε from by field_simp [r0.ne']] using H

#print axioms analytic_thickening_lipschitz
#print axioms BuiltAnalyticTrials.wedgeError_lipschitz
end AdS5CFT4.Perturbative.QSC.MixedQ
