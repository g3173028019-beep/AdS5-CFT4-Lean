import AdS5CFT4.Perturbative.QSCAnalyticParameterData

/-! True mixed-Q family for analytic, possibly infinite
Laurent sources. No finite degree bound: use the same
uniform actual transport construction on compact
families whose physical disk is genuinely analytic.

-/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric
open AdS5CFT4.Perturbative.QSC.ShortCut

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]
theorem AnalyticTrialFamily.exteriorCont(T:AnalyticTrialFamily E):
    ContinuousOn (fun q:E × ℂ   =>   exterior (T.g q.1) q.2) (paramUpper E):=by
  let K:=paramUpper E
  let v:E × ℂ  →  ℂ:=fun q   =>   q.2/(T.g q.1:ℂ)
  have C1:Continuous (fun q:E × ℂ   =>   q.2):=continuous_snd
  have C2:Continuous (fun q:E × ℂ   =>   (T.g q.1:ℂ)):=Complex.continuous_ofReal.comp (T.gCont.comp continuous_fst)
  have V:Continuous v:=C1.div C2 (fun q   =>   ofReal_ne_zero.mpr (T.gPos q.1).ne')
  have M:MapsTo v K (slit 1):=fun q Q   =>   upper_slit 1 _ (upper_rescale _ (T.gPos q.1) _ Q.2)
  have C:ContinuousOn (exterior 1) (slit 1):=fun z Z   =>   (exterior_continuousAt 1 zero_lt_one Z).continuousWithinAt
  exact (C.comp V.continuousOn M).congr (fun q Q   =>   exterior_coupling_scale _ (T.gPos q.1) _ Q.2)

def AnalyticTrialFamily.P(T:AnalyticTrialFamily E)(x:E):ℂ  →  Vec4:=
  laurentP (T.g x) (T.f x)
def AnalyticTrialFamily.R(T:AnalyticTrialFamily E)(x:E)(z:ℂ):Vec4:=chiAction (T.P x z)

theorem AnalyticTrialFamily.PCont(T:AnalyticTrialFamily E):
    ContinuousOn (fun q:E × ℂ   =>   T.P q.1 q.2) (paramUpper E):=by
  let K:=paramUpper E
  let x:E × ℂ → ℂ:=fun q  =>  exterior (T.g q.1) q.2
  have XC:ContinuousOn x K:=T.exteriorCont
  have X0:∀q∈K,x q≠0:=fun q Q  =>  exterior_ne _ _ (T.gPos q.1) (upper_slit _ _ Q.2)
  let v:E × ℂ → ℂ:=fun q  =>  (x q)⁻¹
  have VC:ContinuousOn v K:=XC.inv₀ X0
  have V0:∀q∈K,v q≠0:=fun q Q  =>  inv_ne_zero (X0 q Q)
  apply continuousOn_pi.mpr
  intro a
  have A:ContinuousOn (fun q:E × ℂ  =>  v q^(kinMInt a)) K:=VC.zpow₀ _ (fun q Q  =>  Or.inl (V0 q Q))
  let w:E × ℂ → ℂ:=fun q  =>  v q^2
  have W:ContinuousOn w K:=VC.pow 2
  let f:E × ℂ → ℂ:=fun q  =>  T.f q.1 a q.2
  let map:E × ℂ → E × ℂ:=fun q  =>  (q.1,w q)
  have FC:ContinuousOn f (paramDisk E T.radius):=T.fCont a
  have MC:ContinuousOn map K:=continuous_fst.continuousOn.prodMk W
  have M:MapsTo map K (paramDisk E T.radius):=by
    intro q Q
    have Z:1<‖x q‖:=(exterior_spec (T.g q.1) q.2 (T.gPos q.1) (upper_slit _ _ Q.2)).1
    have J:‖v q‖<1:=by
      unfold v
      rw [norm_inv]
      exact (inv_lt_one₀ (by linarith)).mpr Z
    refine ⟨Set.mem_univ _,?_⟩
    change w q∈closedBall 0 T.radius
    rw [mem_closedBall,dist_eq_norm,sub_zero]
    exact (analytic_trial_arg_bound _ J _ T.radiusOne).le
  have F:ContinuousOn (f ∘ map) K:=FC.comp MC M
  have H:ContinuousOn (fun q:E × ℂ  =>  v q^(kinMInt a)*(f ∘ map) q) K:=A.mul F
  exact H

theorem AnalyticTrialFamily.RCont(T:AnalyticTrialFamily E):
    ContinuousOn (fun q:E × ℂ   =>   T.R q.1 q.2) (paramUpper E):=by
  apply continuousOn_pi.mpr
  intro a
  have P:=fun b   =>   continuousOn_pi.mp T.PCont b
  fin_cases a
  · exact (P 3).neg
  · exact P 2
  · exact (P 1).neg
  · exact P 0

theorem AnalyticTrialFamily.PDiff(T:AnalyticTrialFamily E)(x:E):UpperDiff (T.P x):=
  laurentP_upper_diff _ (T.gPos x) _ (T.laurentAnalytic x)

def AnalyticTrialFamily.upperData(T:AnalyticTrialFamily E)(ρ:ℝ)(ρ0:0<ρ)(ρ1:ρ≤1)
    (Safe:∀x:E,∀w:ℂ,‖w‖≤ρ → chartSafe (T.g x) w):ParameterUpperData (T.data ρ ρ0 ρ1 Safe) where
  P:=T.P
  R:=T.R
  PC:=T.PCont
  RC:=T.RCont
  PDiff:=T.PDiff
  RDiff:=fun x   =>   chiAction_upper_diff _ (T.PDiff x)
  nullReduced:=fun _ _   =>   chiAction_null _
  nullUpper:=fun _ _ _   =>   chiAction_null _
  height:=max 1 ρ⁻¹
  chartP:=by
    intro x z Z
    have H:High ρ z:=⟨(le_max_left _ _).trans_lt Z,(le_max_right _ _).trans_lt Z⟩
    have Q:=Safe x z⁻¹ (high_reciprocal ρ ρ0 z H).le
    exact laurentP_chart_exact _ (T.gPos x) _ z (by linarith [H.1]) Q.2.1 Q.2.2.1 Q.2.2.2
  chartR:=by
    intro x z Z
    have H:High ρ z:=⟨(le_max_left _ _).trans_lt Z,(le_max_right _ _).trans_lt Z⟩
    have Q:=Safe x z⁻¹ (high_reciprocal ρ ρ0 z H).le
    change chiAction (T.P x z)=physicalRChart (T.r x) z
    rw [show T.P x z=physicalPChart (T.p x) z from
      laurentP_chart_exact _ (T.gPos x) _ z (by linarith [H.1]) Q.2.1 Q.2.2.1 Q.2.2.2]
    exact chiAction_physical_chart _ _


structure AnalyticPhysicalTrial(g d:ℝ)(f:Fin 4 → ℂ → ℂ) where
  data:KonishiUpperData d
  actualP:data.P=laurentP g f
  actualR:data.R=(fun w => chiAction (laurentP g f w))
  mixed:KonishiMixedSolution data

structure ContinuousAnalyticTrials(T:AnalyticTrialFamily E) where
  trial:∀x:E,AnalyticPhysicalTrial (T.g x) (T.d x) (T.f x)
  mixedCont:ContinuousOn (fun q:E × ℂ => (trial q.1).mixed.Q q.2) (paramUpper E)

theorem analytic_trial_family_exists(T:AnalyticTrialFamily E):Nonempty (ContinuousAnalyticTrials T):=by
  obtain ⟨ρ,ρ0,ρ1,S⟩:=chart_safe_uniform T.g T.gCont T.gPos
  let A:=T.upperData ρ ρ0 ρ1 S
  obtain ⟨Q⟩:=parameter_mixed_exists A
  have P(x:E):(A.at x).P=laurentP (T.g x) (T.f x):=by rfl
  have R(x:E):(A.at x).R=(fun w => chiAction (laurentP (T.g x) (T.f x) w)):=by rfl
  let trial(x:E):AnalyticPhysicalTrial (T.g x) (T.d x) (T.f x):=⟨A.at x,P x,R x,Q.sol x⟩
  exact ⟨⟨trial,Q.continuous⟩⟩

#print axioms AnalyticTrialFamily.PCont
#print axioms analytic_trial_family_exists
end AdS5CFT4.Perturbative.QSC.MixedQ
