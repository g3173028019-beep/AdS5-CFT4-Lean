import AdS5CFT4.Perturbative.QSCOmegaPeriodicDescent

/-! Bounded periodic zero-mode completeness for the original
rapidity problem, not only for a guessed function in z. Any
candidate's true i-periodicity gives its descended chart and
its holomorphy; an independent continuous matched difference
through the cut is the precise RH no-jump hypothesis. The
source field is the actual original coth integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Set
set_option backward.isDefEq.respectTransparency false

theorem actual_omega_periodic_complete(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))
    (h D:ℂ→ℂ)(P:Function.Periodic h I)
    (A:∀u,OffCut g (expCoord u)→DifferentiableAt ℂ h u)
    (C : ∀z,z≠0→ContinuousAt D z)
    (E:∀z,OffCut g z→z≠0→D z=expDescend h z-sourceField g f z)
    (M:ℝ)(B:∀u,‖expCoord u‖<endRadius g∨endLarge g<‖expCoord u‖→‖h u‖≤M):
    ∃W:ℂ,∀u,OffCut g (expCoord u)→h u=rawOmega g f u+W:=by
  have B0(z:ℂ)(Z:z≠0)(Q:‖z‖<endRadius g∨endLarge g<‖z‖):‖expDescend h z‖≤M:=by
    change ‖h (expLift z)‖≤M
    apply B
    rwa [exp_lift_inverse z Z]
  have D0(z:ℂ)(Z:OffCut g z)(N:z≠0):DifferentiableAt ℂ (expDescend h) z:=
    exp_descend_offcut_diff g h P A z N Z
  obtain ⟨W,J⟩:=actual_omega_rapidity_complete g G f F (expDescend h) D C D0 E M B0
  refine ⟨W,fun u U=>?_⟩
  simpa only [exp_descend_actual h P u] using J u U

#print axioms actual_omega_periodic_complete
end AdS5CFT4.Perturbative.QSC.Omega
