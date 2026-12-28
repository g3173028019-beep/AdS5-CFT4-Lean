import AdS5CFT4.Perturbative.BETHEFiniteGGaudinContinuity

/-! Jointly continuous derivative of the original physical SL2 paired
phase, with its own Zhukovsky rational correction and dressing sign.
The positive reduced Jacobian is therefore continuous on the same
finite-real-g physical branch, including the weak limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set BES MagnonRep

def extraOpen:Set (ℝ×ℝ):={z|extraDen z.1 z.2≠0}

theorem extra_joint_smooth_num:ContDiff ℝ 1 (fun z:ℝ×ℝ=>extraNum z.1 z.2):=by
  unfold extraNum amplitude ρ
  have A:ContDiff ℝ 1 (fun z:ℝ×ℝ=>z.1*(4*Real.sin (z.2/2)/(1+energy z.1 z.2))):=
    contDiff_fst.mul ((by fun_prop:ContDiff ℝ 1 (fun z:ℝ×ℝ=>4*Real.sin (z.2/2))).div
      (contDiff_const.add joint_energy_smooth) (fun z=>by change 1+energy z.1 z.2≠0;linarith [energy_ge_one z.1 z.2]))
  exact (A.pow 2).mul (by fun_prop)

theorem extra_joint_smooth_den:ContDiff ℝ 1 (fun z:ℝ×ℝ=>extraDen z.1 z.2):=by
  unfold extraDen amplitude ρ
  have A:ContDiff ℝ 1 (fun z:ℝ×ℝ=>z.1*(4*Real.sin (z.2/2)/(1+energy z.1 z.2))):=
    contDiff_fst.mul ((by fun_prop:ContDiff ℝ 1 (fun z:ℝ×ℝ=>4*Real.sin (z.2/2))).div
      (contDiff_const.add joint_energy_smooth) (fun z=>by change 1+energy z.1 z.2≠0;linarith [energy_ge_one z.1 z.2]))
  exact contDiff_const.add ((A.pow 2).mul (by fun_prop))

theorem extra_open:IsOpen extraOpen:=
  isOpen_ne_fun extra_joint_smooth_den.continuous continuous_const

theorem extra_chart_sub(G:ℝ):Icc (-G) G ×ˢ pairChart G ⊆ extraOpen:=by
  intro z Z
  change extraDen z.1 z.2≠0
  have A:=extraDen_lb (amp_small_chart (abs_le.mpr Z.1) (pairChart_closed_bound Z.2))
  linarith

theorem pair_extra_smooth:ContDiffOn ℝ 1 (fun z:ℝ×ℝ=>pairExtra z.1 z.2) extraOpen:=by
  have A:ContDiffOn ℝ 1 (fun z:ℝ×ℝ=>extraNum z.1 z.2/extraDen z.1 z.2) extraOpen:=
    extra_joint_smooth_num.contDiffOn.div extra_joint_smooth_den.contDiffOn (fun z Z=>Z)
  exact contDiffOn_const.mul A.arctan

theorem physical_sl2_jet_cont(G:ℝ)(G0:0≤G):
    ContinuousOn (fun z:ℝ×ℝ=>deriv (anglePairSL2 z.1) z.2) (Icc (-G) G ×ˢ pairChart G):=by
  have A:ContinuousOn (fun z:ℝ×ℝ=>deriv (pairExtra z.1) z.2) (Icc (-G) G ×ˢ pairChart G):=
    (partial_cont_on_open _ _ extra_open pair_extra_smooth).mono (extra_chart_sub G)
  have E(z:ℝ×ℝ)(Z:z∈Icc (-G) G ×ˢ pairChart G):
    deriv (anglePairSL2 z.1) z.2=deriv (scatteringAngle z.1) z.2-
      4*deriv (fun p=>theta z.1 p (-p)) z.2+deriv (pairExtra z.1) z.2:=by
    have H:|z.1|≤G:=abs_le.mpr Z.1
    have D:ContDiffAt ℝ 1 (fun y:ℝ×ℝ=>pairExtra y.1 y.2) z:=
      (pair_extra_smooth z (extra_chart_sub G Z)).contDiffAt (extra_open.mem_nhds (extra_chart_sub G Z))
    have J:DifferentiableAt ℝ (fun p:ℝ=>(z.1,p)) z.2:=(differentiableAt_const z.1).prodMk differentiableAt_id
    have T:DifferentiableAt ℝ (pairExtra z.1) z.2:=
      (D.differentiableAt (by decide)).comp (g:=fun y:ℝ×ℝ=>pairExtra y.1 y.2) (f:=fun p:ℝ=>(z.1,p)) z.2 J
    exact (((scattering_differentiable H Z.2).hasDerivAt.sub
      ((actual_pair_derivative H Z.2).differentiableAt.hasDerivAt.const_mul 4)).add T.hasDerivAt).deriv
  exact (((physical_su2_jet_cont G G0).sub ((actual_pair_momentum_jet_cont G).const_mul 4)).add A).congr E

theorem SL2_branch_gaudin_cont(G:ℝ)(G0:0≤G)(L:ℕ)(branch:ℝ→ℝ)
    (C:ContinuousOn branch (Icc (-G) G))(P:∀g∈Icc (-G) G,branch g∈pairChart G):
    ContinuousOn (fun g=>(L:ℝ)+deriv (anglePairSL2 g) (branch g)) (Icc (-G) G):=by
  have J:ContinuousOn (fun g:ℝ=>(g,branch g)) (Icc (-G) G):=(continuous_id.continuousOn).prodMk C
  have M:MapsTo (fun g:ℝ=>(g,branch g)) (Icc (-G) G) (Icc (-G) G ×ˢ pairChart G):=fun g Hg=>⟨Hg,P g Hg⟩
  have A:ContinuousOn ((fun z:ℝ×ℝ=>deriv (anglePairSL2 z.1) z.2) ∘ (fun g=>(g,branch g))) (Icc (-G) G):=
    (physical_sl2_jet_cont G G0).comp J M
  have B:ContinuousOn (fun g=>deriv (anglePairSL2 g) (branch g)) (Icc (-G) G):=A
  exact continuousOn_const.add B

#print axioms physical_sl2_jet_cont
#print axioms SL2_branch_gaudin_cont
end AdS5CFT4.Perturbative.BetheFiniteG
