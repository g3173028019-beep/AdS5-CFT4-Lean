import AdS5CFT4.Perturbative.QSCCompactAnalyticCauchyBound

/-! Actual normalized root-composed Q functions are jointly
continuous in the compact Laurent parameter and complex root on
a true common open analytic neighborhood of the physical unit circle.
Fixed physical g is sufficient for selecting a nonlinear spectrum
at that coupling; no independent Laurent or mixed-Q assumptions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter Metric
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def pairedRootDomain(g R:ℝ):Set ℂ:=
  analyticRootDomain g R ∩ {w|w⁻¹∈analyticRootDomain g R}

theorem paired_root_domain_open(g R:ℝ):IsOpen (pairedRootDomain g R):=by
  apply isOpen_iff_mem_nhds.mpr
  intro z Z
  have H:=analytic_rootDomain_nhds g R z Z.1
  have J:=analytic_rootDomain_nhds g R z⁻¹ Z.2
  have V:ContinuousAt (fun w:ℂ=>w⁻¹) z:=continuousAt_id.inv₀ Z.1.1.1
  exact inter_mem H (V.tendsto J)

theorem paired_root_domain_circle(g R:ℝ)(G:0<g)(R1:1<R):
    unitRootCircle⊆pairedRootDomain g R:=by
  intro z Z
  exact ⟨unitCircle_domain g R G R1 Z,unitCircle_domain g R G R1 (unitCircle_inv z Z)⟩

def BuiltAnalyticTrials.normalizedRoot {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)
    (p:E)(z:ℂ):Vec4:=analyticRootQRaw g (T.f p) (B.normalizedTrial p).mixed.Q z

theorem BuiltAnalyticTrials.normalizedRoot_joint_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ):
    ContinuousOn (fun q : E × ℂ => B.normalizedRoot g q.1 q.2)
      (univ ×ˢ analyticRootDomain g T.radius):=by
  let K:Set (E × ℂ):=univ ×ˢ analyticRootDomain g T.radius
  have N(q:E × ℂ)(Q:q∈K):q.2≠0:=Q.2.1.1
  have IC:ContinuousOn (fun q : E × ℂ => q.2⁻¹) K:=
    continuous_snd.continuousOn.inv₀ N
  let w:E × ℂ→ℂ:=fun q=>q.2⁻¹^2
  have W:ContinuousOn w K:=IC.pow 2
  let m:E × ℂ→E × ℂ:=fun q=>(q.1,w q)
  have MC:ContinuousOn m K:=continuous_fst.continuousOn.prodMk W
  have MT:MapsTo m K (paramDisk E T.radius):=by
    intro q Q
    refine ⟨mem_univ _,?_⟩
    change w q∈closedBall 0 T.radius
    rw [mem_closedBall,dist_zero_right]
    exact Q.2.2.le
  have L(a:Fin 4):ContinuousOn (fun q : E × ℂ => laurentAtRoot (T.f q.1) q.2 a) K:=by
    have P:=IC.zpow₀ (kinMInt a) (fun q Q=>Or.inl (inv_ne_zero (N q Q)))
    exact P.mul ((T.fCont a).comp MC MT)
  have LP:ContinuousOn (fun q : E × ℂ => laurentAtRoot (T.f q.1) q.2) K:=continuousOn_pi.2 L
  have CR:ContinuousOn (fun q : E × ℂ => chiAction (laurentAtRoot (T.f q.1) q.2)) K:=
    chiAction_continuous.comp_continuousOn LP
  let u:E × ℂ→E × ℂ:=fun q=>(q.1,rapidity g q.2+I/2)
  have UC:ContinuousOn u K:=by
    apply continuous_fst.continuousOn.prodMk
    intro q Q
    have H:ContinuousAt (fun z:ℂ=>rapidity g z+I/2) q.2:=
      (rapidity_diff g q.2 (N q Q)).continuousAt.add continuousAt_const
    exact (H.comp continuous_snd.continuousAt).continuousWithinAt
  have U:MapsTo u K (paramUpper E):=fun q Q=>⟨mem_univ _,Q.2.1.2⟩
  have M:=B.normalized_trial_cont.comp UC U
  have J:=actual_downQ_continuous.comp_continuousOn (CR.prodMk M)
  exact J

def BuiltAnalyticTrials.normalizedWedge {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)
    (p:E)(z:ℂ):Mat4:=analyticWedgeRoot g (T.f p) (B.normalizedTrial p).mixed.Q z

theorem BuiltAnalyticTrials.normalizedWedge_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ):
    ContinuousOn (fun q : E × ℂ => B.normalizedWedge g q.1 q.2)
      (univ ×ˢ pairedRootDomain g T.radius):=by
  let K:Set (E × ℂ):=univ ×ˢ pairedRootDomain g T.radius
  have A:ContinuousOn (fun q : E × ℂ => B.normalizedRoot g q.1 q.2) K:=
    B.normalizedRoot_joint_cont g |>.mono (fun q Q=>⟨Q.1,Q.2.1⟩)
  let invmap:E × ℂ→E × ℂ:=fun q=>(q.1,q.2⁻¹)
  have MC:ContinuousOn invmap K:=continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.inv₀ (fun q Q=>Q.2.1.1.1))
  have MT:MapsTo invmap K (univ ×ˢ analyticRootDomain g T.radius):=
    fun q Q=>⟨Q.1,Q.2.2⟩
  have D:=B.normalizedRoot_joint_cont g |>.comp MC MT
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  have P(i:Fin 4):ContinuousOn (fun q : E × ℂ => B.normalizedRoot g q.1 q.2 i) K:=
    (continuous_apply i).comp_continuousOn A
  have Q(i:Fin 4):ContinuousOn (fun q : E × ℂ => B.normalizedRoot g q.1 q.2⁻¹ i) K:=
    (continuous_apply i).comp_continuousOn D
  exact (((P i).mul (Q j)).sub ((Q i).mul (P j))).neg

theorem BuiltAnalyticTrials.normalizedWedge_diff {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)
    (p:E)(z:ℂ)(Z:z∈pairedRootDomain g T.radius):DifferentiableAt ℂ (B.normalizedWedge g p) z:=by
  let q:ℂ→Mat4:=(B.normalizedTrial p).mixed.Q
  have A(i:Fin 4):AnalyticAt ℂ (fun z=>analyticRootQRaw g (T.f p) q z i) z:=
    analytic_raw_rootQ_analytic g T.radius (T.f p) q (T.fAnalytic p) (B.normalizedTrial p).mixed.upperHolomorphic z Z.1 i
  have B0(i:Fin 4):AnalyticAt ℂ (fun z=>analyticRootQRaw g (T.f p) q z⁻¹ i) z:=
    (analytic_raw_rootQ_analytic g T.radius (T.f p) q (T.fAnalytic p) (B.normalizedTrial p).mixed.upperHolomorphic z⁻¹ Z.2 i).comp
      (analyticAt_id.inv Z.1.1.1)
  apply AnalyticAt.differentiableAt
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  exact (((A i).mul (B0 j)).sub ((B0 i).mul (A j))).neg

#print axioms BuiltAnalyticTrials.normalizedRoot_joint_cont
#print axioms BuiltAnalyticTrials.normalizedWedge_cont
#print axioms BuiltAnalyticTrials.normalizedWedge_diff
end AdS5CFT4.Perturbative.QSC.MixedQ
