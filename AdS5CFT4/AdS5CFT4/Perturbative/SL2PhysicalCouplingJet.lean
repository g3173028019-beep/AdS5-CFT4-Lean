import AdS5CFT4.Perturbative.BESCouplingPairContinuity

/-! Actual SL(2) paired phase coupling partial, with its own rational
Zhukovsky correction and the full BES derivative, on the open small-p
chart. This is a regular real chart of the asymptotic Bethe equation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter MagnonRep BES
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem partial_g_jet(f:ℝ×ℝ→ℝ)(S:Set (ℝ×ℝ))(O:IsOpen S)
    (F:ContDiffOn ℝ 1 f S)(z:ℝ×ℝ)(Z:z∈S):
    HasDerivAt (fun g=>f (g,z.2)) (fderiv ℝ f z (1,0)) z.1:=by
  have A:HasDerivAt (fun g:ℝ=>(g,z.2)) (1,0) z.1:=(hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have D:ContDiffAt ℝ 1 f z:=(F z Z).contDiffAt (O.mem_nhds Z)
  exact (D.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq z.1 A rfl

theorem partial_g_cont(f:ℝ×ℝ→ℝ)(S:Set (ℝ×ℝ))(O:IsOpen S)
    (F:ContDiffOn ℝ 1 f S):
    ContinuousOn (fun z:ℝ×ℝ=>deriv (fun g=>f (g,z.2)) z.1) S:=by
  exact ((F.continuousOn_fderiv_of_isOpen O (by simp)).clm_apply continuousOn_const).congr
    (fun z Z=>(partial_g_jet f S O F z Z).deriv)

theorem coupling_chart_closed(G:ℝ):couplingChart G⊆Icc (-G) G ×ˢ pairChart G:=
    fun z Z=>⟨⟨Z.1.1.le,Z.1.2.le⟩,Z.2⟩

theorem SL2_g_jet {g G p:ℝ}(Z:(g,p)∈couplingChart G):
    HasDerivAt (fun a=>anglePairSL2 a p)
      (deriv (fun a=>bareAngle a p) g-
       2*(∑'k:ℕ×ℕ,termG g p (-p) k)+deriv (fun a=>pairExtra a p) g) g:=by
  have H:|(g:ℝ)|<G:=abs_lt.mpr Z.1
  have T:=coupling_chart_closed G Z
  have A:=partial_g_jet _ _ base_strip_open bare_joint_smooth (g,p)
    (chart_in_strip G ((abs_nonneg g).trans H.le) T)
  have B:=partial_g_jet _ _ extra_open pair_extra_smooth (g,p) (extra_chart_sub G T)
  have C:=actual_phaseG_derivative H (pairChart_closed_bound Z.2)
  have D:HasDerivAt (fun a=>bareAngle a p) (deriv (fun a=>bareAngle a p) g) g:=A.differentiableAt.hasDerivAt
  have E:HasDerivAt (fun a=>pairExtra a p) (deriv (fun a=>pairExtra a p) g) g:=B.differentiableAt.hasDerivAt
  have J:HasDerivAt (fun a=>bareAngle a p-2*theta a p (-p)+pairExtra a p) _ g:=
    (D.sub (C.const_mul 2)).add E
  apply J.congr_of_eventuallyEq
  exact Eventually.of_forall (fun a=>by unfold anglePairSL2 scatteringAngle;ring)

theorem SL2_actual_g_partial_cont(G:ℝ)(G0:0≤G):
    ContinuousOn (fun z:ℝ×ℝ=>deriv (fun g=>anglePairSL2 g z.2) z.1) (couplingChart G):=by
  have A:ContinuousOn (fun z:ℝ×ℝ=>deriv (fun g=>bareAngle g z.2) z.1) (couplingChart G):=
    (partial_g_cont _ _ base_strip_open bare_joint_smooth).mono ((chart_in_strip G G0).trans' (coupling_chart_closed G))
  have B:ContinuousOn (fun z:ℝ×ℝ=>deriv (fun g=>pairExtra g z.2) z.1) (couplingChart G):=
    (partial_g_cont _ _ extra_open pair_extra_smooth).mono ((extra_chart_sub G).trans' (coupling_chart_closed G))
  apply ((A.sub ((actual_pairG_jet_cont G).const_mul 2)).add B).congr
  intro z Z
  change deriv (fun g=>anglePairSL2 g z.2) z.1=deriv (fun g=>bareAngle g z.2) z.1-2*deriv (fun g=>theta g z.2 (-z.2)) z.1+deriv (fun g=>pairExtra g z.2) z.1
  rw [(SL2_g_jet Z).deriv,(actual_phaseG_derivative (abs_lt.mpr Z.1) (pairChart_closed_bound Z.2)).deriv]

#print axioms SL2_g_jet
#print axioms SL2_actual_g_partial_cont
end AdS5CFT4.Perturbative.BetheFiniteG
