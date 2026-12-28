import AdS5CFT4.Perturbative.QSCOmegaFamilyFiniteCharge

/-! The genuine same-state finite-height approximation of the full
nonlinear Qω residual, with exact measured finite-height PV and
moment integrals, converges uniformly on the entire closed cut.
No numerical integration error is implicit in this definition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem uniform_pair_same {X V W:Type*} [PseudoMetricSpace V] [PseudoMetricSpace W]
    (K:Set X)(a:ℕ→X→V)(b:ℕ→X→W)(u:X→V)(v:X→W)
    (A:TendstoUniformlyOn a u atTop K)(D:TendstoUniformlyOn b v atTop K):
    TendstoUniformlyOn (fun n x=>(a n x,b n x)) (fun x=>(u x,v x)) atTop K:=by
  rw [Metric.tendstoUniformlyOn_iff] at A D ⊢
  intro ε P
  filter_upwards [A ε P,D ε P] with n L R x X
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨L x X,R x X⟩

theorem uniform_pv_combine {X:Type*} [TopologicalSpace X](K:Set X)(KC:IsCompact K)
    (w j p:ℕ→X→Mat4)(W J P:X→Mat4)(c:ℂ)
    (A:TendstoUniformlyOn w W atTop K)(D:TendstoUniformlyOn j J atTop K)
    (H:TendstoUniformlyOn p P atTop K)
    (WC:ContinuousOn W K)(JC:ContinuousOn J K)(PC:ContinuousOn P K):
    TendstoUniformlyOn (fun n x=>w n x+j n x+c • p n x) (fun x=>W x+J x+c • P x) atTop K:=by
  have L:=uniform_pair_same K w j W J A D
  have R:=uniform_pair_same K (fun n x=>(w n x,j n x)) p (fun x=>(W x,J x)) P L H
  let h:(Mat4 × Mat4) × Mat4→Mat4:=fun w=>w.1.1+w.1.2+c • w.2
  have C:Continuous h:=((continuous_fst.fst).add (continuous_fst.snd)).add (continuous_snd.const_smul c)
  exact compact_uniform_cont_comp (V:=(Mat4 × Mat4) × Mat4) (Y:=Mat4) K KC _ _ R
    ((WC.prodMk JC).prodMk PC) h C

def BuiltAnalyticTrials.regularFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(n:ℕ)(p:E)(t:ℝ):Mat4:=
  omegaPhysicalRegular g (B.bankFinite g n false p) (B.bankFinite g n true p) (B.modeFinite g n p) t

theorem omegaPVPart_joint{E:Type*} [PseudoMetricSpace E] [CompactSpace E](a b:ℝ)(A:a≤b)
    (F:E→ℝ→Mat4)(C:ContinuousOn (fun q:E × ℝ=>F q.1 q.2) (univ ×ˢ Icc a b))
    (Za:∀p,F p a=0)(Zb:∀p,F p b=0)(M:ℝ)(M0:0≤M)
    (H:∀p:E,∀x∈Icc a b,∀y∈Icc a b,‖F p y-F p x‖≤M*Real.sqrt |y-x|):
    ContinuousOn (fun q:E × ℝ=>omegaPVPart a b (F q.1) q.2) (univ ×ˢ Icc a b):=by
  have L:=omega_family_subPV_joint a b A F C M M0 H
  have R:=omega_family_PVlog_joint a b A F C Za Zb M M0 H
  exact L.add R

theorem BuiltAnalyticTrials.PVPart_exp_joint {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    ContinuousOn (fun q:E × ℝ=>omegaPVPart (Omega.cutLo g) (Omega.cutHi g)
      (B.expDensity g q.1) q.2) (univ ×ˢ Omega.cutSegment g):=by
  let a:=Omega.cutLo g
  let b:=Omega.cutHi g
  have A:a≤b:=Omega.expReal_strictMono.monotone (by linarith)
  obtain ⟨M,M0,H⟩:=B.expDensity_uniform_holder g G
  have Za(p:E):B.expDensity g p a=0:=(B.familyDensity_endpoints g G p).1
  have Zb(p:E):B.expDensity g p b=0:=(B.familyDensity_endpoints g G p).2
  exact omegaPVPart_joint a b A (B.expDensity g) (B.expDensity_joint_cont g G) Za Zb M M0 H

theorem physical_exp_comp_cont {Y:Type*} [TopologicalSpace Y](g:ℝ)(G:0<g)
    (F:E × ℝ→Y)(C:ContinuousOn F (univ ×ˢ Omega.cutSegment g)):
    ContinuousOn (fun q:E × ℝ=>F (q.1,Omega.expReal q.2)) (univ ×ˢ Icc (-2*g) (2*g)):=by
  let m:E × ℝ→E × ℝ:=fun q=>(q.1,Omega.expReal q.2)
  have E0:Continuous Omega.expReal:=by unfold Omega.expReal;fun_prop
  have MC:Continuous m:=continuous_fst.prodMk (E0.comp continuous_snd)
  have MT:MapsTo m (univ ×ˢ Icc (-2*g) (2*g)) (univ ×ˢ Omega.cutSegment g):=by
    intro q Q
    refine ⟨mem_univ _,?_⟩
    change Omega.expReal q.2∈Omega.cutSegment g
    rw [←Omega.expReal_image g G]
    exact ⟨q.2,Q.2,rfl⟩
  exact C.comp MC.continuousOn MT

theorem BuiltAnalyticTrials.PVPart_exact_joint {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    ContinuousOn (fun q:E × ℝ=>omegaPVPart (Omega.cutLo g) (Omega.cutHi g)
      (B.expDensity g q.1) (Omega.expReal q.2)) (univ ×ˢ Icc (-2*g) (2*g)):=
  physical_exp_comp_cont (Y:=Mat4) g G _ (B.PVPart_exp_joint g G)

theorem BuiltAnalyticTrials.regularFinite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    TendstoUniformlyOn (fun n (q:E × ℝ)=>B.regularFinite g n q.1 q.2)
      (fun q:E × ℝ=>omegaPhysicalRegular g (B.bankQ g false q.1) (B.bankQ g true q.1)
        (B.familyMode g q.1) q.2) atTop (univ ×ˢ Icc (-2*g) (2*g)):=by
  let K:Set (E × ℝ):=univ ×ˢ Icc (-2*g) (2*g)
  have KC:IsCompact K:=isCompact_univ.prod isCompact_Icc
  let m:E × ℝ→E × ℝ:=fun q=>(q.1,Omega.expReal q.2)
  have MT:MapsTo m K (univ ×ˢ Omega.cutSegment g):=by
    intro q Q
    refine ⟨mem_univ _,?_⟩
    change Omega.expReal q.2∈Omega.cutSegment g
    rw [←Omega.expReal_image g G]
    exact ⟨q.2,Q.2,rfl⟩
  let p:ℕ→E × ℝ→Mat4:=fun n q=>omegaPVPart (Omega.cutLo g) (Omega.cutHi g)
    (B.densityFinite g n q.1) (Omega.expReal q.2)
  let P:E × ℝ→Mat4:=fun q=>omegaPVPart (Omega.cutLo g) (Omega.cutHi g)
    (B.expDensity g q.1) (Omega.expReal q.2)
  have H:TendstoUniformlyOn p P atTop K:=((B.PVPart_finite_uniform g G).comp m).mono MT
  have A:TendstoUniformlyOn (fun n (q:E × ℝ)=>B.modeFinite g n q.1)
      (fun q=>B.familyMode g q.1) atTop K:=
    ((B.modeFinite_uniform g G).comp Prod.fst).mono (fun q _=>mem_univ _)
  have D:TendstoUniformlyOn (fun n (q:E × ℝ)=>B.momentFinite g n q.1)
      (fun q=>B.familyMoment g q.1) atTop K:=
    ((B.momentFinite_uniform g G).comp Prod.fst).mono (fun q _=>mem_univ _)
  have W:ContinuousOn (fun q:E × ℝ=>B.familyMode g q.1) K:=((B.familyMode_cont g G).comp continuous_fst).continuousOn
  have J:ContinuousOn (fun q:E × ℝ=>B.familyMoment g q.1) K:=((B.familyMoment_cont g G).comp continuous_fst).continuousOn
  have V:=uniform_pv_combine K KC _ _ p _ _ P (I/(2*Real.pi)) A D H W J (B.PVPart_exact_joint g G)
  unfold BuiltAnalyticTrials.regularFinite omegaPhysicalRegular omegaRegular omegaConstant
  exact V

def BuiltAnalyticTrials.residualFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(n:ℕ)(p:E)(t:ℝ):Vec4:=
  B.regularFinite g n p t*ᵥchiAction (B.bankFinite g n false p t)-B.bankFinite g n true p t

theorem physical_residual_continuous:
    Continuous (fun w:(Mat4 × Vec4) × Vec4=>w.1.1*ᵥchiAction w.1.2-w.2):=by
  have C:Continuous (fun w:(Mat4 × Vec4) × Vec4=>chiAction w.1.2):=chiAction_continuous.comp continuous_fst.snd
  apply continuous_pi
  intro i
  have J(k:Fin 4):Continuous (fun w:(Mat4 × Vec4) × Vec4=>w.1.1 i k * chiAction w.1.2 k):=
    ((continuous_apply k).comp ((continuous_apply i).comp continuous_fst.fst)).mul ((continuous_apply k).comp C)
  change Continuous (fun w:(Mat4 × Vec4) × Vec4=>(∑k:Fin 4,w.1.1 i k*chiAction w.1.2 k)-w.2 i)
  simp only [Fin.sum_univ_four]
  exact ((((J 0).add (J 1)).add (J 2)).add (J 3)).sub ((continuous_apply i).comp continuous_snd)

theorem uniform_residual_combine {X:Type*} [TopologicalSpace X](K:Set X)(KC:IsCompact K)
    (w:ℕ→X→Mat4)(q qt:ℕ→X→Vec4)(W:X→Mat4)(Q Qt:X→Vec4)
    (A:TendstoUniformlyOn w W atTop K)(D:TendstoUniformlyOn q Q atTop K)(H:TendstoUniformlyOn qt Qt atTop K)
    (WC:ContinuousOn W K)(QC:ContinuousOn Q K)(TC:ContinuousOn Qt K):
    TendstoUniformlyOn (fun n x=>w n x*ᵥchiAction (q n x)-qt n x) (fun x=>W x*ᵥchiAction (Q x)-Qt x) atTop K:=by
  have L:=uniform_pair_same K w q W Q A D
  have R:=uniform_pair_same K (fun n x=>(w n x,q n x)) qt (fun x=>(W x,Q x)) Qt L H
  exact compact_uniform_cont_comp (V:=(Mat4 × Vec4) × Vec4) (Y:=Vec4) K KC _ _ R
    ((WC.prodMk QC).prodMk TC) _ physical_residual_continuous

theorem BuiltAnalyticTrials.residualFinite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    TendstoUniformlyOn (fun n (q:E × ℝ)=>B.residualFinite g n q.1 q.2)
      (fun q:E × ℝ=>B.familyResidual g q.1 q.2) atTop (univ ×ˢ Icc (-2*g) (2*g)):=by
  let K:Set (E × ℝ):=univ ×ˢ Icc (-2*g) (2*g)
  have KC:IsCompact K:=isCompact_univ.prod isCompact_Icc
  exact uniform_residual_combine K KC _ _ _ _ _ _ (B.regularFinite_uniform g G)
    (B.bankFinite_uniform g G false) (B.bankFinite_uniform g G true) (B.familyRegular_joint g G)
    (B.bankJoint_cont g G false) (B.bankJoint_cont g G true)

#print axioms BuiltAnalyticTrials.regularFinite_uniform
#print axioms BuiltAnalyticTrials.residualFinite_uniform
end AdS5CFT4.Perturbative.QSC.MixedQ
