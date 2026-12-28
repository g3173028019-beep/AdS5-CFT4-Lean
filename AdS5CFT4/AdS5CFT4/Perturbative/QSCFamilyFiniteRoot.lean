import AdS5CFT4.Perturbative.QSCFamilyFiniteUpper

/-! Actual finite QQ approximants converge uniformly on every compact
regular physical root chart. This goes beyond finitely many cut
samples and provides a route to derivative and PV error control. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter Metric
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.rootFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(n:ℕ)
    (p:E)(z:ℂ):Vec4:=analyticRootQRaw g (T.f p) (B.normalizedUpperFinite n p) z

theorem family_root_source_cont {T:AnalyticTrialFamily E}(g:ℝ):
    ContinuousOn (fun q:E × ℂ=>chiAction (laurentAtRoot (T.f q.1) q.2))
      (univ ×ˢ analyticRootDomain g T.radius):=by
  let K:Set (E × ℂ):=univ ×ˢ analyticRootDomain g T.radius
  have N(q:E × ℂ)(Q:q∈K):q.2≠0:=Q.2.1.1
  have IC:ContinuousOn (fun q:E × ℂ=>q.2⁻¹) K:=continuous_snd.continuousOn.inv₀ N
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
  have L(a:Fin 4):ContinuousOn (fun q:E × ℂ=>laurentAtRoot (T.f q.1) q.2 a) K:=
    (IC.zpow₀ (kinMInt a) (fun q Q=>Or.inl (inv_ne_zero (N q Q)))).mul ((T.fCont a).comp MC MT)
  exact chiAction_continuous.comp_continuousOn (continuousOn_pi.2 L)

theorem family_root_rapidity_cont (g R:ℝ):
    ContinuousOn (fun q:E × ℂ=>(q.1,rapidity g q.2+I/2)) (univ ×ˢ analyticRootDomain g R):=by
  apply continuous_fst.continuousOn.prodMk
  intro q Q
  have H:ContinuousAt (fun z:ℂ=>rapidity g z+I/2) q.2:=
    (rapidity_diff g q.2 Q.2.1.1).continuousAt.add continuousAt_const
  exact (H.comp continuous_snd.continuousAt).continuousWithinAt

theorem BuiltAnalyticTrials.rootFinite_entry_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(K:Set (E × ℂ))(KC:IsCompact K)(KU:K⊆univ ×ˢ analyticRootDomain g T.radius)(i:Fin 4):
    TendstoUniformlyOn (fun n q=>B.rootFinite g n q.1 q.2 i)
      (fun q=>B.normalizedRoot g q.1 q.2 i) atTop K:=by
  let m:E × ℂ→E × ℂ:=fun q=>(q.1,rapidity g q.2+I/2)
  let V:=m '' K
  have VC:IsCompact V:=KC.image_of_continuousOn ((family_root_rapidity_cont (E:=E) g T.radius).mono KU)
  have VU:V⊆paramUpper E:=by
    rintro _ ⟨q,Q,rfl⟩
    exact ⟨mem_univ _,(KU Q).2.1.2⟩
  have H:=B.normalizedUpperFinite_uniform V VC VU
  have J:TendstoUniformlyOn (fun n q=>B.normalizedUpperFinite n q.1 (rapidity g q.2+I/2))
      (fun q=>(B.normalizedTrial q.1).mixed.Q (rapidity g q.2+I/2)) atTop K:=
    (H.comp m).mono (fun q Q=>⟨q,Q,rfl⟩)
  let r:E × ℂ→Vec4:=fun q=>chiAction (laurentAtRoot (T.f q.1) q.2)
  obtain ⟨M,C⟩:=KC.exists_bound_of_continuousOn ((family_root_source_cont (T:=T) g).mono KU)
  exact uniform_cut_projection K r _ _ J (max 1 M) (by positivity)
    (fun q Q=>(C q Q).trans (le_max_right _ _)) i

theorem uniform_finite_pi {X ι:Type*} [Fintype ι](K:Set X)(f:ℕ→X→ι→ℂ)(u:X→ι→ℂ)
    (H:∀i,TendstoUniformlyOn (fun n x=>f n x i) (fun x=>u x i) atTop K):
    TendstoUniformlyOn f u atTop K:=by
  simp only [Metric.tendstoUniformlyOn_iff,dist_eq_norm] at H ⊢
  intro ε E0
  have J:∀ᶠn:ℕ in atTop,∀i:ι,∀x∈K,‖u x i-f n x i‖<ε:=eventually_all.2 (fun i=>H i ε E0)
  filter_upwards [J] with n N x X
  exact (pi_norm_lt_iff E0).mpr (fun i=>N i x X)

theorem BuiltAnalyticTrials.rootFinite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(K:Set (E × ℂ))(KC:IsCompact K)(KU:K⊆univ ×ˢ analyticRootDomain g T.radius):
    TendstoUniformlyOn (fun n q=>B.rootFinite g n q.1 q.2) (fun q=>B.normalizedRoot g q.1 q.2) atTop K:=
  uniform_finite_pi K _ _ (B.rootFinite_entry_uniform g K KC KU)

theorem BuiltAnalyticTrials.rootFinite_analytic {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(n:ℕ)(p:E)(z:ℂ)(Z:z∈analyticRootDomain g T.radius)(i:Fin 4):
    AnalyticAt ℂ (fun w=>B.rootFinite g n p w i) z:=
  analytic_raw_rootQ_analytic g T.radius (T.f p) (B.normalizedUpperFinite n p)
    (T.fAnalytic p) (B.normalizedUpperFinite_diff n p) z Z i

#print axioms BuiltAnalyticTrials.rootFinite_uniform
#print axioms BuiltAnalyticTrials.rootFinite_analytic
end AdS5CFT4.Perturbative.QSC.MixedQ
