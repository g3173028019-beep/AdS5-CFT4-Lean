import AdS5CFT4.Perturbative.QSCOmegaUniformEnds

/-! Actual Cauchy integral plus a constant gives the unique
bounded physical Qω jump solution on the exponential chart.
The independent candidate must be holomorphic off the cut,
bounded at both ends, and have genuinely matched boundary
difference (continuous across the cut, no extra endpoint singularity).
This is the usual no-jump Riemann–Hilbert uniqueness hypothesis,
not merely a formal equality at isolated collocation points. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex MeasureTheory Set Filter Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem offcut_of_im(g:ℝ)(z:ℂ)(Z:z.im≠0):OffCut g z:=by
  intro y Y E
  apply Z
  rw [E,Complex.ofReal_im]

theorem actual_omega_RH_complete(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))
    (h D:ℂ→ℂ)(C : ∀z,z≠0→ContinuousAt D z)
    (A:∀z,OffCut g z→z≠0→DifferentiableAt ℂ h z)
    (E:∀z,OffCut g z→z≠0→D z=h z-sourceField g f z)
    (M:ℝ)(B:∀z,z≠0→‖z‖<endRadius g∨endLarge g<‖z‖→‖h z‖≤M):
    ∃W:ℂ,∀z,OffCut g z→z≠0→h z=sourceField g f z+W:=by
  have H(z:ℂ)(Z:OffCut g z)(N:z≠0):DifferentiableAt ℂ D z:=by
    have P: D=ᶠ[𝓝 z](fun w=>h w-sourceField g f w):=by
      filter_upwards [(cauchy_off_open g).mem_nhds Z,isOpen_ne.mem_nhds N] with w W V
      exact E w W V
    exact ((A z Z N).sub (sourceField_diff g G f F z Z)).congr_of_eventuallyEq P
  obtain ⟨M1,B1⟩:=sourceField_end_bounded g G f F
  have DD(z:ℂ)(Z:z.im≠0):DifferentiableAt ℂ D z:=
    H z (offcut_of_im g z Z) (fun N=>Z (by simp [N]))
  have H0(z:ℂ)(N:z≠0)(Z:‖z‖<endRadius g):DifferentiableAt ℂ D z:=
    H z (end_separated_offcut g G z (Or.inl Z)) N
  have DB(z:ℂ)(N:z≠0)(Z:‖z‖<endRadius g∨endLarge g<‖z‖):‖D z‖≤M+M1:=by
    rw [E z (end_separated_offcut g G z Z) N]
    exact (norm_sub_le _ _).trans (add_le_add (B z N Z) (B1 z Z))
  obtain ⟨W,L⟩:=bounded_punctured_no_jump_constant D C DD (endRadius g) (endLarge g) (M+M1)
    (endRadius_pos g) (end_radius_lt_large g G) H0 DB
  refine ⟨W,?_⟩
  intro z Z N
  have K:=L z N
  rw [E z Z N] at K
  linear_combination K

theorem actual_omega_rapidity_complete(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))
    (h D:ℂ→ℂ)(C : ∀z,z≠0→ContinuousAt D z)
    (A:∀z,OffCut g z→z≠0→DifferentiableAt ℂ h z)
    (E:∀z,OffCut g z→z≠0→D z=h z-sourceField g f z)
    (M:ℝ)(B:∀z,z≠0→‖z‖<endRadius g∨endLarge g<‖z‖→‖h z‖≤M):
    ∃W:ℂ,∀u,OffCut g (expCoord u)→h (expCoord u)=rawOmega g f u+W:=by
  obtain ⟨W,L⟩:=actual_omega_RH_complete g G f F h D C A E M B
  refine ⟨W,?_⟩
  intro u U
  rw [L _ U (Complex.exp_ne_zero _),actual_omega_cauchy g G f F u U]
  rfl

#print axioms actual_omega_RH_complete
#print axioms actual_omega_rapidity_complete
end AdS5CFT4.Perturbative.QSC.Omega
