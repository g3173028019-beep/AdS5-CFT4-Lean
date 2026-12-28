import AdS5CFT4.Perturbative.QSCOmegaFamilyChebyshev

/-! Genuine finite-height QQ transport on every compact subset of
the actual upper half-plane, in the same explicit physical normalized
column gauge as the nonlinear objective. The height is chosen once
for the whole family and all upper points, not separately at samples. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter Metric
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.upperHeight {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T):ℕ:=
  heightIndex B.built.height 0

theorem BuiltAnalyticTrials.upperHeight_spec {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (z:ℂ)(Z:0<z.im)(n:ℕ):Above B.built.height (rising z (B.upperHeight+n)):=by
  have P:=heightIndex_spec B.built.height 0
  unfold Above at P ⊢
  rw [rising_im,Complex.zero_im,zero_add] at P
  rw [rising_im]
  push_cast
  unfold BuiltAnalyticTrials.upperHeight
  linarith [Nat.cast_nonneg (α:=ℝ) n]

def BuiltAnalyticTrials.upperFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(n:ℕ)
    (p:E)(z:ℂ):Mat4:=
  zChain (T.P p) (T.R p) z (B.upperHeight+n)*(B.built.seed.at p).full (rising z (B.upperHeight+n))

def BuiltAnalyticTrials.normalizedUpperFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(n:ℕ)
    (p:E)(z:ℂ):Mat4:=
  pairedQ (T.p p 0) (T.d p) (B.upperFinite n p z)

theorem BuiltAnalyticTrials.upperFinite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (K:Set (E × ℂ))(KC:IsCompact K)(KU:K⊆paramUpper E):
    TendstoUniformlyOn (fun n q=>B.upperFinite n q.1 q.2)
      (fun q=>(B.trials.trial q.1).mixed.Q q.2) atTop K:=by
  have H:=actual_upper_finite_uniform B.upperData B.built.seed B.built.bounds B.built.height
    B.built.high B.built.asym B.built.forward K KC KU B.upperHeight
    (fun q Q=>by simpa using B.upperHeight_spec q.2 (KU Q).2 0)
  exact H.congr_right (fun q _=> (B.built.literal q.1 q.2).symm)

theorem BuiltAnalyticTrials.normalizedUpperFinite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (K:Set (E × ℂ))(KC:IsCompact K)(KU:K⊆paramUpper E):
    TendstoUniformlyOn (fun n q=>B.normalizedUpperFinite n q.1 q.2)
      (fun q=>(B.normalizedTrial q.1).mixed.Q q.2) atTop K:=by
  let A:E × ℂ→Mat4:=fun q=>diagonal (pairColumnScale (T.p q.1 0) (T.d q.1))
  have C:Continuous A:=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases H:i=j
    · subst j
      simp only [A,diagonal_apply_eq]
      exact (B.pairScale_cont i).comp (continuous_fst : Continuous (Prod.fst : E × ℂ→E))
    · simpa only [A,diagonal_apply_ne _ H] using (continuous_const : Continuous (fun _ : E × ℂ => (0:ℂ)))
  obtain ⟨M,H⟩:=KC.exists_bound_of_continuousOn C.continuousOn
  have J:=B.upperFinite_uniform K KC KU
  rw [Metric.tendstoUniformlyOn_iff] at J ⊢
  intro ε E0
  let L:=max M 1
  have L0:0<L:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [J (ε/L) (div_pos E0 L0)] with n N q Q
  have P:=N q Q
  rw [dist_eq_norm] at P ⊢
  change ‖(B.normalizedTrial q.1).mixed.Q q.2-B.normalizedUpperFinite n q.1 q.2‖<ε
  rw [B.normalizedTrial_actual]
  change ‖(B.trials.trial q.1).mixed.Q q.2*A q-B.upperFinite n q.1 q.2*A q‖<ε
  rw [←sub_mul]
  calc
    _≤‖(B.trials.trial q.1).mixed.Q q.2-B.upperFinite n q.1 q.2‖*‖A q‖:=norm_mul_le _ _
    _≤‖(B.trials.trial q.1).mixed.Q q.2-B.upperFinite n q.1 q.2‖*L:=
      mul_le_mul_of_nonneg_left ((H q Q).trans (le_max_left _ _)) (norm_nonneg _)
    _<ε:=(lt_div_iff₀ L0).mp P

theorem BuiltAnalyticTrials.upperFinite_diff {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(n:ℕ)
    (p:E)(z:ℂ)(Z:0<z.im):MatrixDiffAt (B.upperFinite n p) z:=by
  have P:=B.upperHeight_spec z Z n
  have V:High (B.built.bounds.allBounds p).radius (rising z (B.upperHeight+n)):=by
    rw [B.built.bounds.radiusEq]
    exact B.built.high _ P
  unfold BuiltAnalyticTrials.upperFinite
  exact matrixDiff_mul _ _ z
    (zChain_upper_diff _ _ (B.upperData.PDiff p) (B.upperData.RDiff p) z Z _)
    (matrixDiff_comp _ _ z (full_seed_diff (B.built.seed.at p) (B.built.bounds.allBounds p) _ V)
      (by unfold rising;fun_prop))

theorem BuiltAnalyticTrials.normalizedUpperFinite_diff {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(n:ℕ)
    (p:E)(z:ℂ)(Z:0<z.im):MatrixDiffAt (B.normalizedUpperFinite n p) z:=
  matrixDiff_mul _ _ _ (B.upperFinite_diff n p z Z) (matrixDiff_const _ _)

#print axioms BuiltAnalyticTrials.normalizedUpperFinite_uniform
#print axioms BuiltAnalyticTrials.normalizedUpperFinite_diff
end AdS5CFT4.Perturbative.QSC.MixedQ
