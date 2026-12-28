import AdS5CFT4.Perturbative.QSCOmegaSmallHolderPV

/-! Actual finite-height normalized QQ cut density gives a genuinely
convergent subtracted physical PV integral, uniformly in both
compact Laurent parameters and the whole cut coordinate. The
error is bounded by its derived vanishing half-Hölder modulus. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def omegaPVPart(a b:ℝ)(F:ℝ→Mat4)(x:ℝ):Mat4:=
  (∫y,omegaSubPV F x y ∂cutMeasure a b)+(Omega.PVlog a b x:ℂ) • F x

theorem omega_subPV_diff(F G:ℝ→Mat4)(x y:ℝ):
    omegaSubPV (F-G) x y=omegaSubPV F x y-omegaSubPV G x y:=by
  unfold omegaSubPV
  simp only [Pi.sub_apply,←smul_sub]
  congr 1
  abel

theorem omega_PVPart_diff(a b:ℝ)(F G:ℝ→Mat4)(x:ℝ)
    (A:Integrable (omegaSubPV F x) (cutMeasure a b))(B:Integrable (omegaSubPV G x) (cutMeasure a b)):
    omegaPVPart a b (F-G) x=omegaPVPart a b F x-omegaPVPart a b G x:=by
  unfold omegaPVPart
  simp_rw [omega_subPV_diff,integral_sub A B,Pi.sub_apply,smul_sub]
  abel

theorem omega_PVPart_error_bound(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(x:ℝ)(X:x∈Icc a b)
    (FC:ContinuousOn F (Icc a b))(Za:F a=0)(Zb:F b=0)(M:ℝ)(M0:0≤M)
    (H:∀u∈Icc a b,∀v∈Icc a b,‖F v-F u‖≤M*Real.sqrt |v-u|)
    (C:ℝ)(K:∀s∈Icc (0:ℝ) (b-a),Real.sqrt s*|Real.log s|≤C):
    ‖omegaPVPart a b F x‖≤M*((∫v,omegaHalfSing v ∂cutMeasure (-(b-a)) (b-a))+2*C):=by
  unfold omegaPVPart
  calc
    _≤‖∫y,omegaSubPV F x y ∂cutMeasure a b‖+‖(Omega.PVlog a b x:ℂ) • F x‖:=norm_add_le _ _
    _≤M*(∫v,omegaHalfSing v ∂cutMeasure (-(b-a)) (b-a))+2*M*C:=
      add_le_add (omega_subPV_norm_bound a b F x X FC M M0 (H x X))
        (omega_PVlog_norm_bound a b A F x X Za Zb M M0 H C K)
    _=_:=by ring

theorem BuiltAnalyticTrials.densityFinite_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(n:ℕ)(p:E):
    ContinuousOn (B.densityFinite g n p) (Omega.cutSegment g):=by
  have Q(b:Bool)(i:Fin 4):ContinuousOn (fun t=>B.bankFinite g n b p t i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g T.radius G T.radiusOne (T.f p) (B.normalizedUpperFinite n p)
      (T.fAnalytic p) (B.normalizedUpperFinite_diff n p) b i
  exact omega_exp_cont g G (B.bankFinite g n false p) (B.bankFinite g n true p) (Q false) (Q true)

theorem BuiltAnalyticTrials.densityError_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(n:ℕ)(p:E):
    ContinuousOn (B.densityError g n p) (Omega.cutSegment g):=
  (B.densityFinite_cont g G n p).sub (compact_cut_family_fiber_cont (Omega.cutLo g) (Omega.cutHi g)
    (B.expDensity g) (B.expDensity_joint_cont g G) p)

theorem BuiltAnalyticTrials.densityFinite_integrable {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(n:ℕ)(p:E)(x:ℝ)(X:x∈Omega.cutSegment g):
    Integrable (omegaSubPV (B.densityFinite g n p) x) (cutMeasure (Omega.cutLo g) (Omega.cutHi g)):=by
  obtain ⟨M,M0,H⟩:=analytic_Qwedge_holder g T.radius G T.radiusOne (T.f p) (B.normalizedUpperFinite n p)
    (T.fAnalytic p) (B.normalizedUpperFinite_diff n p)
  exact omega_sub_holder_fiber _ _ _ (B.densityFinite_cont g G n p) x M X M0 (H x X)

theorem BuiltAnalyticTrials.densityExact_integrable {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(p:E)(x:ℝ)(X:x∈Omega.cutSegment g):
    Integrable (omegaSubPV (B.expDensity g p) x) (cutMeasure (Omega.cutLo g) (Omega.cutHi g)):=by
  obtain ⟨M,M0,H⟩:=B.expDensity_uniform_holder g G
  exact omega_sub_holder_fiber _ _ _ (compact_cut_family_fiber_cont (Omega.cutLo g) (Omega.cutHi g)
    (B.expDensity g) (B.expDensity_joint_cont g G) p) x M X M0 (H p x X)

theorem BuiltAnalyticTrials.PVPart_finite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    TendstoUniformlyOn (fun n (q:E × ℝ)=>omegaPVPart (Omega.cutLo g) (Omega.cutHi g) (B.densityFinite g n q.1) q.2)
      (fun q:E × ℝ=>omegaPVPart (Omega.cutLo g) (Omega.cutHi g) (B.expDensity g q.1) q.2)
      atTop (univ ×ˢ Omega.cutSegment g):=by
  let a:=Omega.cutLo g
  let b:=Omega.cutHi g
  have A:a≤b:=Omega.expReal_strictMono.monotone (by linarith)
  obtain ⟨C,C0,L⟩:=sqrt_log_abs_bound (b-a) (sub_nonneg.mpr A)
  let M:=max 1 ((∫v,omegaHalfSing v ∂cutMeasure (-(b-a)) (b-a))+2*C)
  have M0:0<M:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε E0
  have D:0<ε/(2*M):=by positivity
  filter_upwards [B.densityError_holder g G (ε/(2*M)) D] with n N q Q
  have H:=omega_PVPart_error_bound a b A (B.densityError g n q.1) q.2 Q.2
    (B.densityError_cont g G n q.1) (B.densityError_endpoints g G n q.1).1
    (B.densityError_endpoints g G n q.1).2 (ε/(2*M)) D.le (N q.1) C L
  have J:=omega_PVPart_diff a b (B.densityFinite g n q.1) (B.expDensity g q.1) q.2
    (B.densityFinite_integrable g G n q.1 q.2 Q.2) (B.densityExact_integrable g G q.1 q.2 Q.2)
  change ‖omegaPVPart a b (B.densityFinite g n q.1-B.expDensity g q.1) q.2‖≤_ at H
  rw [J] at H
  rw [dist_eq_norm,norm_sub_rev]
  refine H.trans_lt ?_
  calc
    _≤(ε/(2*M))*M:=mul_le_mul_of_nonneg_left (le_max_right _ _) D.le
    _=ε/2:=by field_simp [M0.ne']
    _<ε:=by linarith

#print axioms BuiltAnalyticTrials.PVPart_finite_uniform
end AdS5CFT4.Perturbative.QSC.MixedQ
