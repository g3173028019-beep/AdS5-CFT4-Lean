import AdS5CFT4.Perturbative.QSCParameterMixedExistence
import AdS5CFT4.Perturbative.QSCKonishiMixedReflection

/-! Genuine uniform convergence of finite downward
transport on any compact regular physical rapidity
set. The high normalized ordered convergence is
upgraded to unnormalized actual finite matrices by
compact seed bounds, then continued down via a fixed
compact-bounded finite physical chain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter Set
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem uniform_bounded_left_mul {Y:Type*}(K:Set Y)(A:Y→Mat4)(B:ℕ→Y→Mat4)(C:Y→Mat4)
    (H:TendstoUniformlyOn B C atTop K)(M:ℝ)(M0:0<M)(Bound:∀q∈K,‖A q‖≤M):
    TendstoUniformlyOn (fun n q=>A q*B n q) (fun q=>A q*C q) atTop K:=by
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε ε0
  filter_upwards [H (ε/M) (div_pos ε0 M0)] with n N q Q
  have V:=N q Q
  rw [dist_eq_norm] at V ⊢
  rw [←mul_sub]
  calc
    _≤‖A q‖*‖C q-B n q‖:=norm_mul_le _ _
    _≤M*‖C q-B n q‖:=mul_le_mul_of_nonneg_right (Bound q Q) (norm_nonneg _)
    _<ε:=by nlinarith [(lt_div_iff₀ M0).mp V]

theorem actual_upper_high_finite_uniform {X:KinParameterData E}(A:ParameterUpperData X)
    (S:FamilyMatrixSeed X 16)(B:FamilySeedBounds S)(K:Set (E × ℂ))(KC:IsCompact K)
    (KH:K⊆paramHigh E B.radius)(KA:∀q∈K,Above A.height q.2):
    TendstoUniformlyOn
      (fun n q=>zChain (A.P q.1) (A.R q.1) q.2 n*(S.at q.1).full (rising q.2 n))
      (fun q=>(S.at q.1).highQ q.2) atTop K:=by
  let F:E × ℂ→Mat4:=fun q=>(S.at q.1).full q.2
  have FC:ContinuousOn F K:=(param_full_continuous S B.radius).mono KH
  obtain ⟨M,MB⟩:=KC.exists_bound_of_continuousOn FC
  have H:=param_ordered_uniform S B A.nullReduced
  have H0:TendstoUniformlyOn (fun (n:ℕ) (q:E × ℂ)=>ordered ((S.at q.1).defects q.2) n)
      (fun q=>orderedLimit ((S.at q.1).defects q.2)) atTop K:=H.mono KH
  have W:=uniform_bounded_left_mul K F _ _ H0 (max 1 M) (by positivity)
    (fun q Q=>(MB q Q).trans (le_max_right _ _))
  rw [Metric.tendstoUniformlyOn_iff] at W ⊢
  intro ε ε0
  filter_upwards [W ε ε0] with n Hn q Q
  have Z:High (B.allBounds q.1).radius q.2:=by rw [B.radiusEq];exact (KH Q).2
  have J: F q*ordered ((S.at q.1).defects q.2) n=
      zChain (A.P q.1) (A.R q.1) q.2 n*(S.at q.1).full (rising q.2 n):=by
    have C0:zChain (A.P q.1) (A.R q.1) q.2 n=zChain (physicalPChart (X.p q.1)) (physicalRChart (X.r q.1)) q.2 n:=chart_chain_actual (A.at q.1) q.2 (KA q Q) n
    rw [C0]
    exact actual_finite_seed _ _ _ _ (fun i=>high_full_seed_det (S.at q.1) (B.allBounds q.1) _ (high_rising _ _ Z i)) n
  have V:=Hn q Q
  change dist (F q*orderedLimit ((S.at q.1).defects q.2))
    (F q*ordered ((S.at q.1).defects q.2) n)<ε at V
  rw [J] at V
  exact V

theorem actual_upper_finite_uniform {X:KinParameterData E}(A:ParameterUpperData X)
    (S:FamilyMatrixSeed X 16)(B:FamilySeedBounds S)(H:ℝ)
    (High0:∀z,Above H z→High B.radius z)(Asym:∀z,Above H z→Above A.height z)
    (T:∀x z,Above H z→(S.at x).highQ z=zTransfer (A.P x) (A.R x) z*(S.at x).highQ (z+I))
    (K:Set (E × ℂ))(KC:IsCompact K)(KU:K⊆paramUpper E)
    (m:ℕ)(M:∀q∈K,Above H (rising q.2 m)):
    TendstoUniformlyOn
      (fun n q=>zChain (A.P q.1) (A.R q.1) q.2 (m+n)*(S.at q.1).full (rising q.2 (m+n)))
      (fun q=>extendUpper (A.P q.1) (A.R q.1) (S.at q.1).highQ H q.2) atTop K:=by
  let v:E × ℂ→E × ℂ:=fun q=>(q.1,rising q.2 m)
  have VC:Continuous v:=by simpa [v,rising] using paramUp_continuous (E:=E) (m:ℝ)
  let L:=v '' K
  have LC:IsCompact L:=KC.image VC
  have LH:L⊆paramHigh E B.radius:=by
    rintro _ ⟨q,Q,rfl⟩
    exact ⟨mem_univ _,High0 _ (M q Q)⟩
  have LA:∀q∈L,Above A.height q.2:=by
    rintro _ ⟨q,Q,rfl⟩
    exact Asym _ (M q Q)
  have U:=actual_upper_high_finite_uniform A S B L LC LH LA
  let f:ℕ→E × ℂ→Mat4:=fun n q=>zChain (A.P q.1) (A.R q.1) (rising q.2 m) n*
    (S.at q.1).full (rising (rising q.2 m) n)
  let h:E × ℂ→Mat4:=fun q=>(S.at q.1).highQ (rising q.2 m)
  have V:TendstoUniformlyOn f h atTop K:=by
    rw [Metric.tendstoUniformlyOn_iff] at U ⊢
    intro ε ε0
    filter_upwards [U ε ε0] with n N q Q
    exact N (v q) ⟨q,Q,rfl⟩
  let A0:E × ℂ→Mat4:=fun q=>zChain (A.P q.1) (A.R q.1) q.2 m
  have AC:ContinuousOn A0 K:=(param_zChain_upper A.P A.R A.PC A.RC m).mono KU
  obtain ⟨C,CB⟩:=KC.exists_bound_of_continuousOn AC
  have M0:=uniform_bounded_left_mul K A0 f h V (max 1 C) (by positivity)
    (fun q Q=>(CB q Q).trans (le_max_right _ _))
  rw [Metric.tendstoUniformlyOn_iff] at M0 ⊢
  intro ε ε0
  filter_upwards [M0 ε ε0] with n N q Q
  have J:=N q Q
  have E0:A0 q*h q=extendUpper (A.P q.1) (A.R q.1) (S.at q.1).highQ H q.2:=
    (extend_at_any_height _ _ _ H (T q.1) q.2 m (M q Q)).symm
  have E1:A0 q*f n q=zChain (A.P q.1) (A.R q.1) q.2 (m+n)*(S.at q.1).full (rising q.2 (m+n)):=by
    unfold A0 f
    rw [zChain_append,rising_add,Matrix.mul_assoc]
  rwa [E0,E1] at J

#print axioms actual_upper_high_finite_uniform
#print axioms actual_upper_finite_uniform
end AdS5CFT4.Perturbative.QSC.MixedQ
