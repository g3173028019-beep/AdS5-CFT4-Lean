import AdS5CFT4.Perturbative.BESPhysicalMomentumJetContinuity

/-! Actual momentum Jacobian continuous along finite-g SU2 and SL2
branches. The full charge derivative estimate is used before the
finite radical/arctan derivatives. No assumption of exact finite-volume
state norm; the derivative is from the actual asymptotic Bethe counts. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Set
set_option backward.isDefEq.respectTransparency false

theorem partial_cont_on_open(f:ℝ×ℝ→ℝ)(S:Set (ℝ×ℝ))(O:IsOpen S)
    (F:ContDiffOn ℝ 1 f S):
    ContinuousOn (fun z:ℝ×ℝ=>deriv (fun p=>f (z.1,p)) z.2) S:=by
  have E(z:ℝ×ℝ)(Z:z∈S):deriv (fun p=>f (z.1,p)) z.2=fderiv ℝ f z (0,1):=by
    have A:HasDerivAt (fun p:ℝ=>(z.1,p)) (0,1) z.2:=(hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    have D:ContDiffAt ℝ 1 f z:=(F z Z).contDiffAt (O.mem_nhds Z)
    exact ((D.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq z.2 A (by simp)).deriv
  exact ((F.continuousOn_fderiv_of_isOpen O (by simp)).clm_apply continuousOn_const).congr E

def baseStrip:Set (ℝ×ℝ):=univ ×ˢ Ioo (-1) 1

theorem base_strip_open:IsOpen baseStrip:=isOpen_univ.prod isOpen_Ioo

theorem chart_in_strip(G:ℝ)(G0:0≤G):Icc (-G) G ×ˢ pairChart G ⊆ baseStrip:=by
  intro z Z
  exact ⟨mem_univ _,⟨by linarith [Z.2.1,radius_le_one G0],by linarith [Z.2.2,radius_le_one G0]⟩⟩

theorem bare_joint_smooth:ContDiffOn ℝ 1 (fun z:ℝ×ℝ=>bareAngle z.1 z.2) baseStrip:=by
  have N:ContDiff ℝ 1 (fun z:ℝ×ℝ=>sin (z.2/2)):=by fun_prop
  have C:ContDiff ℝ 1 (fun z:ℝ×ℝ=>cos (z.2/2)):=by fun_prop
  have J:ContDiffOn ℝ 1 (fun z:ℝ×ℝ=>cotRecip z.1 z.2) baseStrip:=by
    unfold cotRecip
    exact N.contDiffOn.div (joint_energy_smooth.mul C).contDiffOn (fun z Z=>by
      exact mul_ne_zero (energy_pos _ _).ne' (by linarith [cos_small (abs_le.mpr ⟨Z.2.1.le,Z.2.2.le⟩)]))
  unfold bareAngle
  exact contDiffOn_const.mul J.arctan

theorem physical_su2_jet_cont(G:ℝ)(G0:0≤G):
    ContinuousOn (fun z:ℝ×ℝ=>deriv (scatteringAngle z.1) z.2) (Icc (-G) G ×ˢ pairChart G):=by
  have A:ContinuousOn (fun z:ℝ×ℝ=>deriv (bareAngle z.1) z.2) (Icc (-G) G ×ˢ pairChart G):=
    (partial_cont_on_open _ _ base_strip_open bare_joint_smooth).mono (chart_in_strip G G0)
  have E(z:ℝ×ℝ)(Z:z∈Icc (-G) G ×ˢ pairChart G):
    deriv (scatteringAngle z.1) z.2= deriv (bareAngle z.1) z.2+
      2*deriv (fun p=>theta z.1 p (-p)) z.2:=by
    have B:|z.2|≤1:=(pairChart_closed_bound Z.2).trans (radius_le_one G0)
    have H:|z.1|≤G:=abs_le.mpr Z.1
    exact ((bare_differentiable_at B).hasDerivAt.add
      ((actual_pair_derivative H Z.2).differentiableAt.hasDerivAt.const_mul 2)).deriv
  exact (A.add ((actual_pair_momentum_jet_cont G).const_mul 2)).congr E

set_option backward.isDefEq.respectTransparency true

/-- This physical Jacobian is evaluated on the same selected real
branch, not on a different state at each coupling. -/
theorem SU2_branch_gaudin_cont(G:ℝ)(G0:0≤G)(L:ℕ)(branch:ℝ→ℝ)
    (C:ContinuousOn branch (Icc (-G) G))(P:∀g∈Icc (-G) G,branch g∈pairChart G):
    ContinuousOn (fun g=>(L:ℝ)-deriv (scatteringAngle g) (branch g)) (Icc (-G) G):=by
  have J:ContinuousOn (fun g:ℝ=>(g,branch g)) (Icc (-G) G):=(continuous_id.continuousOn).prodMk C
  have M:MapsTo (fun g:ℝ=>(g,branch g)) (Icc (-G) G) (Icc (-G) G ×ˢ pairChart G):=fun g Hg=>⟨Hg,P g Hg⟩
  have A:ContinuousOn ((fun z:ℝ×ℝ=>deriv (scatteringAngle z.1) z.2) ∘ (fun g=>(g,branch g))) (Icc (-G) G):=
    (physical_su2_jet_cont G G0).comp J M
  have B:ContinuousOn (fun g=>deriv (scatteringAngle g) (branch g)) (Icc (-G) G):=A
  exact continuousOn_const.sub B

theorem SU2_gaudin_ratio_cont(G:ℝ)(G0:0≤G)(L:ℕ)(branch:ℝ→ℝ)
    (C:ContinuousOn branch (Icc (-G) G))(P:∀g∈Icc (-G) G,branch g∈pairChart G)
    (K:totalCap G<(L:ℝ)):
    ContinuousOn (fun g=>(L:ℝ)/((L:ℝ)-deriv (scatteringAngle g) (branch g))) (Icc (-G) G):=
  continuousOn_const.div (SU2_branch_gaudin_cont G G0 L branch C P) (fun g Hg=>
    (positive_reduced_gaudin (abs_le.mpr Hg) (P g Hg) L ((totalCap_uniform (abs_le.mpr Hg)).trans_lt K)).2.ne')

#print axioms physical_su2_jet_cont
#print axioms SU2_gaudin_ratio_cont
end AdS5CFT4.Perturbative.BetheFiniteG
