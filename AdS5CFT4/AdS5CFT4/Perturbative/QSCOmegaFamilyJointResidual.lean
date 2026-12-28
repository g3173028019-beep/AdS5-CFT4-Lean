import AdS5CFT4.Perturbative.QSCOmegaFamilyEndpointJoint

/-! Full physical residual jointly continuous on the whole compact
parameter × physical short-cut cylinder, not merely separately
continuous for fixed sample points. Its actual integrated error
therefore defines a continuous compact nonlinear optimization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem BuiltAnalyticTrials.familyDensity_endpoints {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(p:E):
    B.expDensity g p (Omega.cutLo g)=0∧B.expDensity g p (Omega.cutHi g)=0:=by
  unfold BuiltAnalyticTrials.expDensity BuiltAnalyticTrials.bankQ
  exact analytic_wedge_endpoints g G (T.f p) (B.normalizedTrial p).mixed.Q

theorem BuiltAnalyticTrials.familyExpRegular_joint {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g):
    ContinuousOn (fun q:E × ℝ=>omegaRegular (Omega.cutLo g) (Omega.cutHi g)
      (B.familyMode g q.1+B.familyMoment g q.1) (I/(2*Real.pi)) (B.expDensity g q.1) q.2)
      (univ ×ˢ Omega.cutSegment g):=by
  obtain ⟨M,M0,H⟩:=B.expDensity_uniform_holder g G
  have C:Continuous (fun p:E=>B.familyMode g p+B.familyMoment g p):=
    (B.familyMode_cont g G).add (B.familyMoment_cont g G)
  have Za(p:E):B.expDensity g p (Omega.cutLo g)=0:=(B.familyDensity_endpoints g G p).1
  have Zb(p:E):B.expDensity g p (Omega.cutHi g)=0:=(B.familyDensity_endpoints g G p).2
  have A:Omega.cutLo g≤Omega.cutHi g:=Omega.expReal_strictMono.monotone (by linarith)
  exact omega_family_regular_joint (Omega.cutLo g) (Omega.cutHi g) A
    (B.expDensity g) (fun p=>B.familyMode g p+B.familyMoment g p) (I/(2*Real.pi))
    (B.expDensity_joint_cont g G) C Za Zb M M0 H

theorem BuiltAnalyticTrials.familyRegular_joint {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g):
    ContinuousOn (fun q:E × ℝ=>omegaPhysicalRegular g (B.bankQ g false q.1)
      (B.bankQ g true q.1) (B.familyMode g q.1) q.2) (univ ×ˢ Icc (-2*g) (2*g)):=by
  have V:=B.familyExpRegular_joint g G
  have E0:Continuous Omega.expReal:=by unfold Omega.expReal;fun_prop
  let m:E × ℝ→E × ℝ:=fun q=>(q.1,Omega.expReal q.2)
  have MC:Continuous m:=continuous_fst.prodMk (E0.comp continuous_snd)
  have MT:MapsTo m (univ ×ˢ Icc (-2*g) (2*g)) (univ ×ˢ Omega.cutSegment g):=by
    intro q Q
    refine ⟨mem_univ _,?_⟩
    change Omega.expReal q.2∈Omega.cutSegment g
    rw [←Omega.expReal_image g G]
    exact ⟨q.2,Q.2,rfl⟩
  have W:=V.comp MC.continuousOn MT
  unfold Function.comp m at W
  unfold omegaPhysicalRegular omegaConstant
  unfold BuiltAnalyticTrials.familyMoment BuiltAnalyticTrials.expDensity at W
  exact W

theorem BuiltAnalyticTrials.familyResidual_joint {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g):
    ContinuousOn (fun q:E × ℝ=>B.familyResidual g q.1 q.2) (univ ×ˢ Icc (-2*g) (2*g)):=by
  let K:Set (E × ℝ):=univ ×ˢ Icc (-2*g) (2*g)
  have Q(k:Fin 4):ContinuousOn (fun p:E × ℝ=>B.bankQ g false p.1 p.2 k) K:=
    (continuous_apply k).comp_continuousOn (B.bankJoint_cont g G false)
  have U(k:Fin 4):ContinuousOn (fun p:E × ℝ=>B.bankQ g true p.1 p.2 k) K:=
    (continuous_apply k).comp_continuousOn (B.bankJoint_cont g G true)
  have L(k:Fin 4):ContinuousOn (fun p:E × ℝ=>chiAction (B.bankQ g false p.1 p.2) k) K:=by
    fin_cases k
    · exact (Q 3).neg
    · exact Q 2
    · exact (Q 1).neg
    · exact Q 0
  have A(i j:Fin 4):ContinuousOn (fun p:E × ℝ=>omegaPhysicalRegular g (B.bankQ g false p.1)
      (B.bankQ g true p.1) (B.familyMode g p.1) p.2 i j * chiAction (B.bankQ g false p.1 p.2) j) K:=
    ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
      (B.familyRegular_joint g G))).mul (L j)
  apply continuousOn_pi.2
  intro i
  unfold BuiltAnalyticTrials.familyResidual
  change ContinuousOn (fun p:E × ℝ=>(∑j:Fin 4,omegaPhysicalRegular g (B.bankQ g false p.1)
    (B.bankQ g true p.1) (B.familyMode g p.1) p.2 i j *chiAction (B.bankQ g false p.1 p.2) j)-
      B.bankQ g true p.1 p.2 i) K
  simp only [Fin.sum_univ_four]
  exact ((((A i 0).add (A i 1)).add (A i 2)).add (A i 3)).sub (U i)

#print axioms BuiltAnalyticTrials.familyRegular_joint
#print axioms BuiltAnalyticTrials.familyResidual_joint
end AdS5CFT4.Perturbative.QSC.MixedQ
