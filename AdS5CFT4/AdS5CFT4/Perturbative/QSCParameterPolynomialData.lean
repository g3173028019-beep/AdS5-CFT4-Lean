import AdS5CFT4.Perturbative.QSCParameterInfinityChart
import AdS5CFT4.Perturbative.QSCKonishiPolynomialAnsatz

/-! Actual finite Laurent trial parameters of the
physical Konishi P source, including coupling and
dimension. Compact families may have arbitrary finite
degree but must have jointly continuous coefficient
evaluation; a concrete bounded-degree family is given
separately. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric Polynomial

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

structure KonishiTrialFamily(E:Type*) [TopologicalSpace E] where
  g:E  →  ℝ
  d:E  →  ℝ
  gCont:Continuous g
  dCont:Continuous d
  gPos:∀x,0<g x
  dLow:∀x,4<d x
  dHigh:∀x,d x<5
  c:E  →  Fin 4  →  Polynomial ℂ
  evalCont:∀a,Continuous (fun q:E × ℂ  =>  (c q.1 a).eval q.2)

theorem kinInputA_cont (a:Fin 4):Continuous (fun d:ℝ  =>  kinInputA d a):=by
  fin_cases a <;>simp [kinInputA,kinProducts] <;>fun_prop

theorem KonishiTrialFamily.fCont (T:KonishiTrialFamily E)(a:Fin 4):
    Continuous (fun q:E × ℂ  =>  trialLaurent (T.g q.1) (T.d q.1) (T.c q.1) a q.2):=by
  have G:Continuous (fun q:E × ℂ  =>  (T.g q.1:ℂ)):=Complex.continuous_ofReal.comp (T.gCont.comp continuous_fst)
  have A:=G.zpow₀ (-kinMInt a) (fun q  =>  Or.inl (ofReal_ne_zero.mpr (T.gPos q.1).ne'))
  have C:Continuous (fun q:E × ℂ  =>  kinInputA (T.d q.1) a):=(kinInputA_cont a).comp (T.dCont.comp continuous_fst)
  exact (A.mul C).add (continuous_snd.mul (T.evalCont a))

def KonishiTrialFamily.p (T:KonishiTrialFamily E)(x:E):ℂ  →  Vec4:=
  reducedLaurentP (T.g x) (trialLaurent (T.g x) (T.d x) (T.c x))
def KonishiTrialFamily.r (T:KonishiTrialFamily E)(x:E)(w:ℂ):Vec4:=chiAction (T.p x w)

theorem KonishiTrialFamily.pEven (T:KonishiTrialFamily E)(x:E):
    EvenAnalytic (T.p x):=reducedLaurentP_even_analytic _ (T.gPos x) _
      (fun a w _  =>  trialLaurent_analytic _ _ _ _ _)

theorem KonishiTrialFamily.leading (T:KonishiTrialFamily E)(x:E):T.p x 0=kinInputA (T.d x):=by
  funext a
  rw [KonishiTrialFamily.p,reducedLaurentP_leading]
  exact trialLaurent_leading _ _ (T.gPos x) _ _

theorem KonishiTrialFamily.pJoint (T:KonishiTrialFamily E)(ρ:ℝ)
    (Safe:∀x:E,∀w:ℂ,‖w‖≤ρ → chartSafe (T.g x) w)(a:Fin 4):
    ContinuousOn (fun q:E × ℂ  =>  T.p q.1 q.2 a) (paramDisk E ρ):=by
  let K:=paramDisk E ρ
  let V:E × ℂ → ℂ:=fun q => infinityScale (T.g q.1) q.2
  have C:∀q∈K,chartSafe (T.g q.1) q.2:=fun q Q => Safe q.1 q.2 (by simpa [mem_closedBall,dist_eq_norm] using Q.2)
  have VC:ContinuousOn V K:=by
    intro q Q
    have J:ContinuousAt V q:=chart_family_scale_at T.g T.gCont q (C q Q).1 (C q Q).2.1
    exact J.continuousWithinAt
  have VN:∀q∈K,V q≠0:=fun q Q => (C q Q).2.2.1
  have A:ContinuousOn (fun q:E × ℂ => V q^(kinMInt a)) K:=VC.zpow₀ _ (fun q Q => Or.inl (VN q Q))
  let w:E × ℂ → ℂ:=fun q => (q.2*V q)^2
  have W:ContinuousOn w K:=(continuous_snd.continuousOn.mul VC).pow _
  let f:E × ℂ → ℂ:=fun q => trialLaurent (T.g q.1) (T.d q.1) (T.c q.1) a q.2
  let map:E × ℂ → E × ℂ:=fun q => (q.1,w q)
  have FC:Continuous f:=T.fCont a
  have MC:ContinuousOn map K:=continuous_fst.continuousOn.prodMk W
  have F:ContinuousOn (f ∘ map) K:=FC.comp_continuousOn MC
  have H:ContinuousOn (fun q:E × ℂ => V q^(kinMInt a)*(f ∘ map) q) K:=A.mul F
  apply H.congr
  intro q Q
  unfold KonishiTrialFamily.p reducedLaurentP
  simp only [kinM_as_int,cpow_intCast,V,f,map,w,Function.comp_apply]

theorem KonishiTrialFamily.pAnalytic (T:KonishiTrialFamily E)(x:E)(w:ℂ)
    (Safe:chartSafe (T.g x) w)(a:Fin 4):AnalyticAt ℂ (fun z  =>  T.p x z a) w:=by
  have V:=chart_scale_analytic_at (T.g x) w Safe
  have A:AnalyticAt ℂ (fun z  =>  infinityScale (T.g x) z^(kinMInt a)) w:=V.zpow Safe.2.2.1
  have W:AnalyticAt ℂ (fun z:ℂ  =>  (z*infinityScale (T.g x) z)^2) w:=(analyticAt_id.mul V).pow _
  have F:=trialLaurent_analytic (T.g x) (T.d x) (T.c x) a ((w*infinityScale (T.g x) w)^2)
  have C:=AnalyticAt.comp (g:=trialLaurent (T.g x) (T.d x) (T.c x) a)
    (f:=fun z:ℂ  =>  (z*infinityScale (T.g x) z)^2) F W
  unfold KonishiTrialFamily.p reducedLaurentP
  simp only [kinM_as_int,cpow_intCast]
  exact A.mul C

def KonishiTrialFamily.data (T:KonishiTrialFamily E)(ρ:ℝ)(ρ0:0<ρ)(ρ1:ρ≤1)
    (Safe:∀x:E,∀w:ℂ,‖w‖≤ρ → chartSafe (T.g x) w):KinParameterData E where
  dim:=T.d
  dimCont:=T.dCont
  dimLow:=T.dLow
  dimHigh:=T.dHigh
  p:=T.p
  r:=T.r
  pEven:=T.pEven
  rEven:=fun x  =>  chiAction_even_analytic _ (T.pEven x)
  products:=by intro x a;rw [KonishiTrialFamily.r,T.leading];exact kinInputA_products _ _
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
  pDiff:=fun x a w W  =>  (T.pAnalytic x w (Safe x w (by simpa [mem_closedBall,dist_eq_norm] using W)) a).differentiableAt.differentiableWithinAt
  rDiff:=by
    intro x a w W
    have A(b:Fin 4):DifferentiableWithinAt ℂ (fun z => T.p x z b) (closedBall 0 ρ) w:=(T.pAnalytic x w (Safe x w (by simpa [mem_closedBall,dist_eq_norm] using W)) b).differentiableAt.differentiableWithinAt
    fin_cases a
    · exact (A 3).neg
    · exact A 2
    · exact (A 1).neg
    · exact A 0

#print axioms KonishiTrialFamily.pJoint
#print axioms KonishiTrialFamily.data
end AdS5CFT4.Perturbative.QSC.MixedQ
