import AdS5CFT4.Perturbative.QSCFamilyFiniteRoot

/-! Actual paired-root wedge of finite-height normalized mixed Q
is genuinely holomorphic in the common root chart. Uniform convergence
holds on every compact paired-root neighborhood, by true finite
upper transport, both inverse-root evaluations and the original
bilinear source; no sampled derivative assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem compact_uniform_cont_comp {X V Y:Type*}
    [TopologicalSpace X] [NormedAddCommGroup V] [ProperSpace V] [PseudoMetricSpace Y]
    (K:Set X)(KC:IsCompact K)(f:ℕ→X→V)(u:X→V)(H:TendstoUniformlyOn f u atTop K)
    (C:ContinuousOn u K)(h:V→Y)(HC:Continuous h):
    TendstoUniformlyOn (fun n x=>h (f n x)) (fun x=>h (u x)) atTop K:=by
  obtain ⟨M,L⟩:=KC.exists_bound_of_continuousOn C
  let S:=closedBall (0:V) (max 1 M+1)
  have U:UniformContinuousOn h S:=(isCompact_closedBall _ _).uniformContinuousOn_of_continuous HC.continuousOn
  apply U.comp_tendstoUniformlyOn_eventually _ _ H
  · rw [Metric.tendstoUniformlyOn_iff] at H
    filter_upwards [H 1 zero_lt_one] with n N x X
    have J:=N x X
    rw [mem_closedBall,dist_zero_right]
    have P:‖u x-f n x‖<1:=by simpa only [dist_eq_norm] using J
    calc
      ‖f n x‖≤‖u x-f n x‖+‖u x‖:=by
        have V:=norm_sub_le (u x) (u x-f n x)
        rwa [sub_sub_cancel,add_comm] at V
      _≤max 1 M+1:=by linarith [L x X,le_max_right 1 M]
  · intro x X
    rw [mem_closedBall,dist_zero_right]
    linarith [L x X,le_max_right 1 M]

def BuiltAnalyticTrials.wedgeFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(n:ℕ)
    (p:E)(z:ℂ):Mat4:= -(Qwedge (B.rootFinite g n p z) (B.rootFinite g n p z⁻¹))

theorem BuiltAnalyticTrials.wedgeFinite_diff {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(n:ℕ)(p:E)(z:ℂ)(Z:z∈pairedRootDomain g T.radius):
    DifferentiableAt ℂ (B.wedgeFinite g n p) z:=by
  have A(i:Fin 4):AnalyticAt ℂ (fun z=>B.rootFinite g n p z i) z:=B.rootFinite_analytic g n p z Z.1 i
  have D(i:Fin 4):AnalyticAt ℂ (fun z=>B.rootFinite g n p z⁻¹ i) z:=
    (B.rootFinite_analytic g n p z⁻¹ Z.2 i).comp (analyticAt_id.inv Z.1.1.1)
  apply AnalyticAt.differentiableAt
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  exact (((A i).mul (D j)).sub ((D i).mul (A j))).neg

theorem negative_wedge_continuous:Continuous (fun q:Vec4 × Vec4=> -(Qwedge q.1 q.2)):=by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [Qwedge,Matrix.neg_apply,Matrix.sub_apply,vecMulVec_apply]
  exact ((((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)).sub
    (((continuous_apply i).comp continuous_snd).mul ((continuous_apply j).comp continuous_fst))).neg

theorem compact_wedgeUniform {X:Type*} [TopologicalSpace X](K:Set X)(KC:IsCompact K)
    (f h:ℕ→X→Vec4)(u v:X→Vec4)(A:TendstoUniformlyOn f u atTop K)
    (D:TendstoUniformlyOn h v atTop K)(UC:ContinuousOn u K)(VC:ContinuousOn v K):
    TendstoUniformlyOn (fun n x=> -(Qwedge (f n x) (h n x))) (fun x=> -(Qwedge (u x) (v x))) atTop K:=by
  have J:TendstoUniformlyOn (fun n x=>(f n x,h n x)) (fun x=>(u x,v x)) atTop K:=by
    rw [Metric.tendstoUniformlyOn_iff] at A D ⊢
    intro ε P
    filter_upwards [A ε P,D ε P] with n N L x X
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨N x X,L x X⟩
  exact compact_uniform_cont_comp (V:=Vec4 × Vec4) (Y:=Mat4) K KC
    (fun n x=>(f n x,h n x)) (fun x=>(u x,v x)) J (UC.prodMk VC)
    (fun q=> -(Qwedge q.1 q.2)) negative_wedge_continuous

theorem inverse_root_comp_cont {Y:Type*} [TopologicalSpace Y](g R:ℝ)(f:E × ℂ→Y)
    (C:ContinuousOn f (univ ×ˢ analyticRootDomain g R))
    (K:Set (E × ℂ))(KU:K⊆univ ×ˢ pairedRootDomain g R):
    ContinuousOn (fun q:E × ℂ=>f (q.1,q.2⁻¹)) K:=by
  let m:E × ℂ→E × ℂ:=fun q=>(q.1,q.2⁻¹)
  have MC:ContinuousOn m K:=continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.inv₀ (fun q Q=>(KU Q).2.1.1.1))
  exact C.comp MC (fun q Q=>⟨mem_univ _,(KU Q).2.2⟩)

theorem BuiltAnalyticTrials.rootFinite_inverse_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(K:Set (E × ℂ))(KC:IsCompact K)(KU:K⊆univ ×ˢ pairedRootDomain g T.radius):
    TendstoUniformlyOn (fun n q=>B.rootFinite g n q.1 q.2⁻¹)
      (fun q=>B.normalizedRoot g q.1 q.2⁻¹) atTop K:=by
  let m:E × ℂ→E × ℂ:=fun q=>(q.1,q.2⁻¹)
  have MC:ContinuousOn m K:=continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.inv₀ (fun q Q=>(KU Q).2.1.1.1))
  have V:IsCompact (m '' K):=KC.image_of_continuousOn MC
  have VU:m '' K⊆univ ×ˢ analyticRootDomain g T.radius:=by
    rintro _ ⟨q,Q,rfl⟩
    exact ⟨mem_univ _,(KU Q).2.2⟩
  exact ((B.rootFinite_uniform g (m '' K) V VU).comp m).mono (fun q Q=>⟨q,Q,rfl⟩)

theorem BuiltAnalyticTrials.rootInverse_joint_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(K:Set (E × ℂ))(KU:K⊆univ ×ˢ pairedRootDomain g T.radius):
    ContinuousOn (fun q:E × ℂ=>B.normalizedRoot g q.1 q.2⁻¹) K:=
  inverse_root_comp_cont (Y:=Vec4) g T.radius (fun q:E × ℂ=>B.normalizedRoot g q.1 q.2)
    (B.normalizedRoot_joint_cont g) K KU

theorem BuiltAnalyticTrials.wedgeFinite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(K:Set (E × ℂ))(KC:IsCompact K)(KU:K⊆univ ×ˢ pairedRootDomain g T.radius):
    TendstoUniformlyOn (fun n q=>B.wedgeFinite g n q.1 q.2)
      (fun q=>B.normalizedWedge g q.1 q.2) atTop K:=by
  have U0:K⊆univ ×ˢ analyticRootDomain g T.radius:=fun q Q=>⟨mem_univ _,(KU Q).2.1⟩
  have A:=B.rootFinite_uniform g K KC U0
  have D:=B.rootFinite_inverse_uniform g K KC KU
  have C:ContinuousOn (fun q:E × ℂ=>B.normalizedRoot g q.1 q.2) K:=(B.normalizedRoot_joint_cont g).mono U0
  have V:=B.rootInverse_joint_cont g K KU
  change TendstoUniformlyOn (fun n (q:E × ℂ)=> -(Qwedge (B.rootFinite g n q.1 q.2) (B.rootFinite g n q.1 q.2⁻¹)))
    (fun q:E × ℂ=> -(Qwedge (B.normalizedRoot g q.1 q.2) (B.normalizedRoot g q.1 q.2⁻¹))) atTop K
  exact compact_wedgeUniform K KC _ _ _ _ A D C V

#print axioms BuiltAnalyticTrials.wedgeFinite_uniform
#print axioms BuiltAnalyticTrials.wedgeFinite_diff
end AdS5CFT4.Perturbative.QSC.MixedQ
