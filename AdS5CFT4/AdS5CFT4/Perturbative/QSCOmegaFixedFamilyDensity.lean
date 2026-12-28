import AdS5CFT4.Perturbative.QSCOmegaFamilyPVContinuity

/-! At one fixed finite physical coupling, a compact family of
actual analytic Laurent trials has a common measured wedge
Hölder constant in the original exponential cut coordinate.
The actual moments and the physical regular matrix's parameter
continuity no longer require separate per-trial bounds. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.bankQ {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)
    (b:Bool)(p:E):ℝ→Vec4:=analyticCutQRaw g (T.f p) (B.normalizedTrial p).mixed.Q b

def BuiltAnalyticTrials.expDensity {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)
    (p:E):ℝ→Mat4:=omegaExpDensity (B.bankQ g false p) (B.bankQ g true p)

theorem BuiltAnalyticTrials.bankJoint_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g)(b:Bool):
    ContinuousOn (fun q : E × ℝ => B.bankQ g b q.1 q.2) (univ ×ˢ Icc (-2*g) (2*g)):=by
  let K:Set (E × ℝ):=univ ×ˢ Icc (-2*g) (2*g)
  let m:E × ℝ→E × ℂ:=fun q=>(q.1,bankRoot g b q.2)
  have BN:∀q∈K,‖bankRoot g b q.2‖=1:=by
    intro q Q
    have H:=upperRoot_closed_norm g q.2 G (abs_le.mpr ⟨by linarith [Q.2.1],Q.2.2⟩)
    cases b <;>simp [bankRoot,H,norm_inv]
  have C:ContinuousOn (fun q : E × ℝ => bankRoot g b q.2) K:=by
    have T:Continuous (fun q : E × ℝ => upperRoot g q.2):=(upperRoot_continuous_all g).comp continuous_snd
    cases b
    · exact T.continuousOn
    · exact T.continuousOn.inv₀ (fun q Q=>by
        have H:=upperRoot_closed_norm g q.2 G (abs_le.mpr ⟨by linarith [Q.2.1],Q.2.2⟩)
        exact norm_ne_zero_iff.mp (by rw [H];norm_num))
  have MC:ContinuousOn m K:=continuous_fst.continuousOn.prodMk C
  have MT:MapsTo m K (univ ×ˢ analyticRootDomain g T.radius):=by
    intro q Q
    refine ⟨mem_univ _,unitCircle_domain g T.radius G T.radiusOne ?_⟩
    simp [m,unitRootCircle,mem_sphere_iff_norm,BN q Q]
  apply (B.normalizedRoot_joint_cont g |>.comp MC MT).congr
  intro q Q
  exact (analytic_rootQ_closed_bank g G (T.f q.1) (B.normalizedTrial q.1).mixed.Q q.2
    (abs_le.mpr ⟨by linarith [Q.2.1],Q.2.2⟩) b).symm

theorem BuiltAnalyticTrials.expDensity_joint_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    ContinuousOn (fun q : E × ℝ => B.expDensity g q.1 q.2) (univ ×ˢ Omega.cutSegment g):=by
  let K:Set (E × ℝ):=univ ×ˢ Omega.cutSegment g
  let m:E × ℝ→E × ℂ:=fun q=>(q.1,upperRoot g (Real.log q.2/(2*Real.pi)))
  have P(q:E × ℝ)(Q:q∈K):0<q.2:=(Real.exp_pos _).trans_le Q.2.1
  have L:ContinuousOn (fun q : E × ℝ => Real.log q.2/(2*Real.pi)) K:=
    (continuous_snd.continuousOn.log (fun q Q=>(P q Q).ne')).div_const _
  have MC:ContinuousOn m K:=continuous_fst.continuousOn.prodMk ((upperRoot_continuous_all g).comp_continuousOn L)
  have MT:MapsTo m K (univ ×ˢ pairedRootDomain g T.radius):=by
    intro q Q
    refine ⟨mem_univ _,paired_root_domain_circle g T.radius G T.radiusOne ?_⟩
    rw [unitRootCircle,mem_sphere_iff_norm,sub_zero]
    exact upperRoot_closed_norm g _ G (omega_exp_root_closed g G q.2 Q.2)
  exact (B.normalizedWedge_cont g |>.comp MC MT).congr (fun q Q=>
    omega_exp_wedge_root g G (T.f q.1) (B.normalizedTrial q.1).mixed.Q q.2 Q.2)

theorem BuiltAnalyticTrials.expDensity_uniform_holder {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    ∃M:ℝ,0≤M∧∀p:E,∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖B.expDensity g p y-B.expDensity g p x‖≤M*Real.sqrt |y-x|:=by
  obtain ⟨K,K0,L⟩:=compact_family_uniform_lipschitz unitRootCircle (pairedRootDomain g T.radius)
    (isCompact_sphere _ _) (paired_root_domain_open g T.radius)
    (paired_root_domain_circle g T.radius G T.radiusOne) (B.normalizedWedge g)
    (B.normalizedWedge_cont g) (B.normalizedWedge_diff g)
  obtain ⟨M,M0,H⟩:=omega_exp_root_holder g G
  refine ⟨K*M,mul_nonneg K0 M0,?_⟩
  intro p x X y Y
  unfold BuiltAnalyticTrials.expDensity BuiltAnalyticTrials.bankQ
  rw [omega_exp_wedge_root g G _ _ y Y,omega_exp_wedge_root g G _ _ x X]
  have rootMem(v:ℝ)(V:v∈Omega.cutSegment g):upperRoot g (Real.log v/(2*Real.pi))∈unitRootCircle:=by
    simp [unitRootCircle,mem_sphere_iff_norm,upperRoot_closed_norm g _ G (omega_exp_root_closed g G v V)]
  have E:=L p _ (rootMem x X) _ (rootMem y Y)
  exact E.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (H x X y Y) K0)

#print axioms BuiltAnalyticTrials.expDensity_joint_cont
#print axioms BuiltAnalyticTrials.expDensity_uniform_holder
end AdS5CFT4.Perturbative.QSC.MixedQ
