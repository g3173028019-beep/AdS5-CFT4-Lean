import AdS5CFT4.Perturbative.QSCParameterPolynomialUpper

/-! Actual compact families of infinite Laurent sources.
The finite trial construction extends to genuinely
analytic f_a on a disk of radius R>1 with joint
continuity on that closed disk. Thus degree is not a
fixed truncation; the physical boundary circle is
inside a common regular neighborhood. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

structure AnalyticTrialFamily(E:Type*) [TopologicalSpace E] where
  g:E  →  ℝ
  d:E  →  ℝ
  gCont:Continuous g
  dCont:Continuous d
  gPos:∀x,0<g x
  dLow:∀x,4<d x
  dHigh:∀x,d x<5
  radius:ℝ
  radiusOne:1<radius
  f:E  →  Fin 4  →  ℂ  →  ℂ
  fCont:∀a,ContinuousOn (fun q:E × ℂ => f q.1 a q.2) (paramDisk E radius)
  fAnalytic:∀x a w,‖w‖<radius → AnalyticAt ℂ (f x a) w
  fLeading:∀x a,(g x:ℂ)^(kinMInt a)*f x a 0=kinInputA (d x) a

def AnalyticTrialFamily.p (T:AnalyticTrialFamily E)(x:E):ℂ  →  Vec4:=
  reducedLaurentP (T.g x) (T.f x)
def AnalyticTrialFamily.r (T:AnalyticTrialFamily E)(x:E)(w:ℂ):Vec4:=chiAction (T.p x w)

theorem AnalyticTrialFamily.laurentAnalytic (T:AnalyticTrialFamily E)(x:E):LaurentAnalytic (T.f x):=
  fun a w W => T.fAnalytic x a w (W.trans T.radiusOne)

theorem AnalyticTrialFamily.pEven (T:AnalyticTrialFamily E)(x:E):
    EvenAnalytic (T.p x):=reducedLaurentP_even_analytic _ (T.gPos x) _ (T.laurentAnalytic x)

theorem AnalyticTrialFamily.leading (T:AnalyticTrialFamily E)(x:E):T.p x 0=kinInputA (T.d x):=by
  funext a
  rw [AnalyticTrialFamily.p,reducedLaurentP_leading]
  exact T.fLeading x a

theorem analytic_trial_arg_bound (v:ℂ)(V:‖v‖<1)(R:ℝ)(R1:1<R):‖v^2‖<R:=by
  rw [norm_pow]
  nlinarith [norm_nonneg v]

theorem AnalyticTrialFamily.pJoint (T:AnalyticTrialFamily E)(ρ:ℝ)
    (Safe:∀x:E,∀w:ℂ,‖w‖≤ρ → chartSafe (T.g x) w)(a:Fin 4):
    ContinuousOn (fun q:E × ℂ => T.p q.1 q.2 a) (paramDisk E ρ):=by
  let K:=paramDisk E ρ
  let V:E × ℂ  →  ℂ:=fun q => infinityScale (T.g q.1) q.2
  have C:∀q∈K,chartSafe (T.g q.1) q.2:=fun q Q => Safe q.1 q.2 (by simpa [mem_closedBall,dist_eq_norm] using Q.2)
  have VC:ContinuousOn V K:=by
    intro q Q
    have J:ContinuousAt V q:=chart_family_scale_at T.g T.gCont q (C q Q).1 (C q Q).2.1
    exact J.continuousWithinAt
  have VN:∀q∈K,V q≠0:=fun q Q => (C q Q).2.2.1
  have A:ContinuousOn (fun q:E × ℂ => V q^(kinMInt a)) K:=VC.zpow₀ _ (fun q Q => Or.inl (VN q Q))
  let w:E × ℂ  →  ℂ:=fun q => (q.2*V q)^2
  have W:ContinuousOn w K:=(continuous_snd.continuousOn.mul VC).pow _
  let f:E × ℂ  →  ℂ:=fun q => T.f q.1 a q.2
  let map:E × ℂ  →  E × ℂ:=fun q => (q.1,w q)
  have FC:ContinuousOn f (paramDisk E T.radius):=T.fCont a
  have MC:ContinuousOn map K:=continuous_fst.continuousOn.prodMk W
  have M:MapsTo map K (paramDisk E T.radius):=by
    intro q Q
    refine ⟨Set.mem_univ _,?_⟩
    change w q∈closedBall 0 T.radius
    rw [mem_closedBall,dist_eq_norm,sub_zero]
    exact (analytic_trial_arg_bound _ (C q Q).2.2.2 _ T.radiusOne).le
  have F:ContinuousOn (f ∘ map) K:=FC.comp MC M
  have H:ContinuousOn (fun q:E × ℂ => V q^(kinMInt a)*(f ∘ map) q) K:=A.mul F
  apply H.congr
  intro q Q
  unfold AnalyticTrialFamily.p reducedLaurentP
  simp only [kinM_as_int,cpow_intCast,V,f,map,w,Function.comp_apply]

theorem AnalyticTrialFamily.pAnalytic (T:AnalyticTrialFamily E)(x:E)(w:ℂ)
    (Safe:chartSafe (T.g x) w)(a:Fin 4):AnalyticAt ℂ (fun z => T.p x z a) w:=by
  have V:=chart_scale_analytic_at (T.g x) w Safe
  have A:AnalyticAt ℂ (fun z => infinityScale (T.g x) z^(kinMInt a)) w:=V.zpow Safe.2.2.1
  have W:AnalyticAt ℂ (fun z:ℂ => (z*infinityScale (T.g x) z)^2) w:=(analyticAt_id.mul V).pow _
  have F:=T.fAnalytic x a ((w*infinityScale (T.g x) w)^2)
    (analytic_trial_arg_bound _ Safe.2.2.2 _ T.radiusOne)
  have C:=AnalyticAt.comp (g:=T.f x a)
    (f:=fun z:ℂ => (z*infinityScale (T.g x) z)^2) F W
  unfold AnalyticTrialFamily.p reducedLaurentP
  simp only [kinM_as_int,cpow_intCast]
  exact A.mul C

def AnalyticTrialFamily.data (T:AnalyticTrialFamily E)(ρ:ℝ)(ρ0:0<ρ)(ρ1:ρ≤1)
    (Safe:∀x:E,∀w:ℂ,‖w‖≤ρ → chartSafe (T.g x) w):KinParameterData E where
  dim:=T.d
  dimCont:=T.dCont
  dimLow:=T.dLow
  dimHigh:=T.dHigh
  p:=T.p
  r:=T.r
  pEven:=T.pEven
  rEven:=fun x => chiAction_even_analytic _ (T.pEven x)
  products:=by intro x a;rw [AnalyticTrialFamily.r,T.leading];exact kinInputA_products _ _
  radius:=ρ
  radiusPos:=ρ0
  radiusLe:=ρ1
  pCont:=T.pJoint ρ Safe
  rCont:=by
    intro a
    fin_cases a
    · exact (T.pJoint ρ Safe 3).neg
    · exact T.pJoint ρ Safe 2
    · exact (T.pJoint ρ Safe 1).neg
    · exact T.pJoint ρ Safe 0
  pDiff:=fun x a w W => (T.pAnalytic x w (Safe x w (by simpa [mem_closedBall,dist_eq_norm] using W)) a).differentiableAt.differentiableWithinAt
  rDiff:=by
    intro x a w W
    have A(b:Fin 4):DifferentiableWithinAt ℂ (fun z => T.p x z b) (closedBall 0 ρ) w:=
      (T.pAnalytic x w (Safe x w (by simpa [mem_closedBall,dist_eq_norm] using W)) b).differentiableAt.differentiableWithinAt
    fin_cases a
    · exact (A 3).neg
    · exact A 2
    · exact (A 1).neg
    · exact A 0

#print axioms AnalyticTrialFamily.pJoint
#print axioms AnalyticTrialFamily.data
end AdS5CFT4.Perturbative.QSC.MixedQ
