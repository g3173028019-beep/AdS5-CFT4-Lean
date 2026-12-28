import AdS5CFT4.Perturbative.QSCRealAxisMorera
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Completeness of the bounded constant zero mode in the
exponential rapidity chart. A genuinely continuous no-jump
difference through the finite real cut, holomorphic elsewhere
and bounded at both physical infinities, cannot carry any
extra nonconstant periodic zero mode. The puncture at z=0
is removed by the actual removable singularity theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex MeasureTheory Set Filter Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem bounded_punctured_no_jump_constant(f:ℂ→ℂ)(C : ∀z,z≠0→ContinuousAt f z)
    (H:∀z,z.im≠0→DifferentiableAt ℂ f z)
    (r R M:ℝ)(r0:0<r)(R0:r<R)
    (D:∀z,z≠0→‖z‖<r→DifferentiableAt ℂ f z)
    (B:∀z,z≠0→‖z‖<r∨R<‖z‖→‖f z‖≤M):
    ∃k:ℂ,∀z,z≠0→f z=k:=by
  let f0:=Function.update f 0 (limUnder (𝓝[≠] (0:ℂ)) f)
  have A:DifferentiableOn ℂ f (ball (0:ℂ) r \ {0}):=by
    intro z Z
    exact (D z (by simpa using Z.2) (by simpa [mem_ball,dist_zero_right] using Z.1)).differentiableWithinAt
  have K:BddAbove (norm ∘ f '' (ball (0:ℂ) r \ {0})):=by
    refine ⟨M,?_⟩
    rintro x ⟨z,Z,rfl⟩
    exact B z (by simpa using Z.2) (Or.inl (by simpa [mem_ball,dist_zero_right] using Z.1))
  have J:DifferentiableAt ℂ f0 0:=
    (differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 r0) A K).differentiableAt
      (ball_mem_nhds 0 r0)
  have E(z:ℂ)(Z:z≠0):f0=ᶠ[𝓝 z]f:=by
    filter_upwards [isOpen_ne.mem_nhds Z] with w W
    exact Function.update_of_ne W _ _
  have G:Continuous f0:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases Z:z=0
    · subst z
      exact J.continuousAt
    · exact (C z Z).congr (E z Z).symm
  have F:∀z,z.im≠0→DifferentiableAt ℂ f0 z:=by
    intro z Z
    have Z0:z≠0:=fun V=>Z (by simp [V])
    exact (H z Z).congr_of_eventuallyEq (E z Z0)
  have Entire:=no_jump_entire f0 G F
  obtain ⟨B0,BB0⟩:=isBounded_iff_forall_norm_le.mp
    ((isCompact_closedBall (0:ℂ) R).image G).isBounded
  have BB(z:ℂ)(Z:z∈closedBall (0:ℂ) R):‖f0 z‖≤B0:=BB0 _ ⟨z,Z,rfl⟩
  have Br:Bornology.IsBounded (range f0):=by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨max B0 M,?_⟩
    rintro _ ⟨z,rfl⟩
    by_cases Z:‖z‖≤R
    · exact (BB z (by simpa [mem_closedBall,dist_zero_right] using Z)).trans (le_max_left _ _)
    · have P:R<‖z‖:=lt_of_not_ge Z
      have N:z≠0:=by intro T;rw [T,norm_zero] at P;linarith
      unfold f0
      rw [Function.update_of_ne N]
      exact (B z N (Or.inr P)).trans (le_max_right _ _)
  obtain ⟨c,L⟩:=Entire.exists_const_forall_eq_of_bounded Br
  exact ⟨c,fun z Z=>by simpa only [f0,Function.update_of_ne Z] using L z⟩

#print axioms bounded_punctured_no_jump_constant
end AdS5CFT4.Perturbative.QSC.Omega
