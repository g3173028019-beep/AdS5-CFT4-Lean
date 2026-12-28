import AdS5CFT4.Perturbative.QSCUniformCutProjection

/-! Actual common seed witness for the compact analytic
Laurent family, including a literal finite-height
matrix approximant to each physical cut Q. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Filter
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

structure BuiltAnalyticTrials(T:AnalyticTrialFamily E) where
  radius:ℝ
  radiusPos:0<radius
  radiusLe:radius≤1
  safe:∀x:E,∀w:ℂ,‖w‖≤radius→chartSafe (T.g x) w
  built:BuiltFamilyMixed (T.upperData radius radiusPos radiusLe safe)

def BuiltAnalyticTrials.upperData {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T):=
  T.upperData B.radius B.radiusPos B.radiusLe B.safe

def BuiltAnalyticTrials.trials {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T):ContinuousAnalyticTrials T:=by
  let A:=B.upperData
  let trial(x:E):AnalyticPhysicalTrial (T.g x) (T.d x) (T.f x):=⟨A.at x,rfl,rfl,B.built.family.sol x⟩
  exact ⟨trial,B.built.family.continuous⟩

theorem built_analytic_exists(T:AnalyticTrialFamily E):Nonempty (BuiltAnalyticTrials T):=by
  obtain ⟨ρ,ρ0,ρ1,S⟩:=chart_safe_uniform T.g T.gCont T.gPos
  obtain ⟨Q⟩:=built_family_mixed_exists (T.upperData ρ ρ0 ρ1 S)
  exact ⟨⟨ρ,ρ0,ρ1,S,Q⟩⟩

def physicalCutDomain(E:Type*):Set (E × ℝ):=Set.univ ×ˢ Icc (-1:ℝ) 1

theorem physicalCutDomain_compact:IsCompact (physicalCutDomain E):=isCompact_univ.prod isCompact_Icc

def physicalHalfMap(T:AnalyticTrialFamily E)(q:E × ℝ):E × ℂ:=
  (q.1,((2*T.g q.1*cutClamp q.2:ℝ):ℂ)+I/2)

theorem physicalHalfMap_cont(T:AnalyticTrialFamily E):Continuous (physicalHalfMap T):=by
  let f:E × ℝ→ℝ:=fun q=>2*T.g q.1*cutClamp q.2
  have C:Continuous f:=(continuous_const.mul (T.gCont.comp continuous_fst)).mul (cutClamp_cont.comp continuous_snd)
  exact continuous_fst.prodMk ((Complex.continuous_ofReal.comp C).add continuous_const)

theorem physicalHalfMap_im(T:AnalyticTrialFamily E)(q:E × ℝ):
    (physicalHalfMap T q).2.im=1/2:=by norm_num [physicalHalfMap,Complex.add_im]

def BuiltAnalyticTrials.sampleHeight {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T):ℕ:=
  heightIndex B.built.height (I/2)

theorem BuiltAnalyticTrials.sampleHeight_spec {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(q:E × ℝ):
    Above B.built.height (rising (physicalHalfMap T q).2 B.sampleHeight):=by
  have H:=heightIndex_spec B.built.height (I/2)
  unfold Above at H ⊢
  rw [rising_im] at H
  rw [rising_im,physicalHalfMap_im]
  simpa [BuiltAnalyticTrials.sampleHeight] using H

def BuiltAnalyticTrials.finiteMatrix {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(n:ℕ)(q:E × ℝ):Mat4:=
  let z:=(physicalHalfMap T q).2
  zChain (T.P q.1) (T.R q.1) z (B.sampleHeight+n)*(B.built.seed.at q.1).full (rising z (B.sampleHeight+n))

def BuiltAnalyticTrials.finiteCutQ {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(n:ℕ)(b:Bool)(q:E × ℝ):Vec4:=
  downQ (chiAction (analyticBankP (T.g q.1) (T.f q.1) b (2*T.g q.1*cutClamp q.2))) (B.finiteMatrix n q)

theorem BuiltAnalyticTrials.finiteMatrix_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T):
    TendstoUniformlyOn B.finiteMatrix
      (fun q:E × ℝ=>(B.trials.trial q.1).mixed.Q (physicalHalfMap T q).2) atTop (physicalCutDomain E):=by
  let K:=physicalHalfMap T '' physicalCutDomain E
  have KC:IsCompact K:=physicalCutDomain_compact.image (physicalHalfMap_cont T)
  have KU:K⊆paramUpper E:=by
    rintro _ ⟨q,Q,rfl⟩
    refine ⟨mem_univ _,?_⟩
    change 0<(physicalHalfMap T q).2.im
    rw [physicalHalfMap_im]
    norm_num
  have J:∀q∈K,Above B.built.height (rising q.2 B.sampleHeight):=by
    rintro _ ⟨q,Q,rfl⟩
    exact B.sampleHeight_spec q
  have H:=actual_upper_finite_uniform B.upperData B.built.seed B.built.bounds B.built.height B.built.high B.built.asym
    B.built.forward K KC KU B.sampleHeight J
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε ε0
  filter_upwards [H ε ε0] with n N q Q
  have V:=N (physicalHalfMap T q) ⟨q,Q,rfl⟩
  have E0:(B.trials.trial q.1).mixed.Q (physicalHalfMap T q).2=
      extendUpper (T.P q.1) (T.R q.1) (B.built.seed.at q.1).highQ B.built.height (physicalHalfMap T q).2:=
    B.built.literal q.1 _
  rw [E0]
  exact V

theorem BuiltAnalyticTrials.finiteCutQ_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(b:Bool)(i:Fin 4):
    TendstoUniformlyOn (fun n q=>B.finiteCutQ n b q i)
     (fun q:E × ℝ=>B.trials.scaledCutQ b q.1 q.2 i) atTop (physicalCutDomain E):=by
  let R:E × ℝ→Vec4:=fun q=>chiAction (analyticBankP (T.g q.1) (T.f q.1) b (2*T.g q.1*cutClamp q.2))
  have RC:Continuous R:=chiAction_continuous.comp (T.clampedBankP_cont b)
  obtain ⟨c,C⟩:=physicalCutDomain_compact.exists_bound_of_continuousOn RC.continuousOn
  exact uniform_cut_projection (physicalCutDomain E) R B.finiteMatrix _ B.finiteMatrix_uniform (max 1 c) (by positivity)
    (fun q Q=>(C q Q).trans (le_max_right _ _)) i

#print axioms built_analytic_exists
#print axioms BuiltAnalyticTrials.finiteMatrix_uniform
#print axioms BuiltAnalyticTrials.finiteCutQ_uniform
end AdS5CFT4.Perturbative.QSC.MixedQ
