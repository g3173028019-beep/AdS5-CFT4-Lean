import AdS5CFT4.Perturbative.QSCOmegaFamilyFinitePV

/-! True finite-height Qω moment matrix converges uniformly on
the same physical compact family. The original rapidity
measure, normalizations, and phase elimination are retained. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def omegaRapidityDensity(q qt:ℝ→Vec4)(t:ℝ):Mat4:= -(Qwedge (q t) (qt t))

theorem omega_rapidity_density_entry(q qt:ℝ→Vec4)(t:ℝ)(i j:Fin 4):
    omegaRapidityDensity q qt t i j=Omega.cutWedge q qt i j t:=by
  simp [omegaRapidityDensity,Qwedge,Omega.cutWedge,vecMulVec_apply]

theorem omega_moment_matrix_integral(g:ℝ)(q qt:ℝ→Vec4)
    (H:Integrable (omegaRapidityDensity q qt) (cutMeasure (-2*g) (2*g))):
    Omega.momentMatrix g q qt=(I/2:ℂ) • (∫t,omegaRapidityDensity q qt t ∂cutMeasure (-2*g) (2*g)):=by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,omega_integral_entry _ H]
  unfold Omega.momentMatrix Omega.sourceMoment
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  exact (omega_rapidity_density_entry q qt t i j).symm

theorem uniform_integral_matrix {X:Type*}(a b:ℝ)(f:ℕ→X→ℝ→Mat4)(u:X→ℝ→Mat4)
    (H:TendstoUniformlyOn (fun n (q:X × ℝ)=>f n q.1 q.2) (fun q:X × ℝ=>u q.1 q.2)
      atTop (univ ×ˢ Icc a b))
    (A:∀n x,Integrable (f n x) (cutMeasure a b))
    (D:∀x,Integrable (u x) (cutMeasure a b)):
    TendstoUniformlyOn (fun n x=>∫t,f n x t ∂cutMeasure a b) (fun x=>∫t,u x t ∂cutMeasure a b) atTop univ:=by
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε E0
  let M:=max 1 ((cutMeasure a b).real univ)
  have M0:0<M:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have P:0<ε/(2*M):=by positivity
  filter_upwards [H (ε/(2*M)) P] with n N x _
  rw [dist_eq_norm,←integral_sub (D x) (A n x)]
  have L:∀ᵐt ∂cutMeasure a b,‖u x t-f n x t‖≤ε/(2*M):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with t T
    have V:=N (x,t) ⟨mem_univ _,T⟩
    rw [dist_eq_norm] at V
    exact V.le
  calc
    _≤(ε/(2*M))*((cutMeasure a b).real univ):=norm_integral_le_of_norm_le_const L
    _≤(ε/(2*M))*M:=mul_le_mul_of_nonneg_left (le_max_right _ _) P.le
    _=ε/2:=by field_simp [M0.ne']
    _<ε:=by linarith

def BuiltAnalyticTrials.momentFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(n:ℕ)(p:E):Mat4:=
  Omega.momentMatrix g (B.bankFinite g n false p) (B.bankFinite g n true p)

theorem BuiltAnalyticTrials.bankFinite_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g)
    (n:ℕ)(b:Bool)(p:E):
    ContinuousOn (B.bankFinite g n b p) (Icc (-2*g) (2*g)):=by
  apply continuousOn_pi.2
  intro i
  exact analytic_cutQ_closed_cont g T.radius G T.radiusOne (T.f p) (B.normalizedUpperFinite n p)
    (T.fAnalytic p) (B.normalizedUpperFinite_diff n p) b i

theorem omega_rapidity_density_cont(a b:ℝ)(q qt:ℝ→Vec4)(A:ContinuousOn q (Icc a b))
    (D:ContinuousOn qt (Icc a b)):
    ContinuousOn (omegaRapidityDensity q qt) (Icc a b):=by
  have Q(i:Fin 4):ContinuousOn (fun t:ℝ=>q t i) (Icc a b):=(continuous_apply i).comp_continuousOn A
  have U(i:Fin 4):ContinuousOn (fun t:ℝ=>qt t i) (Icc a b):=(continuous_apply i).comp_continuousOn D
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  simp only [omegaRapidityDensity,Qwedge,Matrix.neg_apply,Matrix.sub_apply,vecMulVec_apply]
  exact (((Q i).mul (U j)).sub ((U i).mul (Q j))).neg

theorem BuiltAnalyticTrials.momentFinite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    TendstoUniformlyOn (B.momentFinite g) (B.familyMoment g) atTop univ:=by
  let a:ℝ:= -2*g
  let b:ℝ:=2*g
  let K:Set (E × ℝ):=univ ×ˢ Icc a b
  have KC:IsCompact K:=isCompact_univ.prod isCompact_Icc
  let f:ℕ→E→ℝ→Mat4:=fun n p=>omegaRapidityDensity (B.bankFinite g n false p) (B.bankFinite g n true p)
  let u:E→ℝ→Mat4:=fun p=>omegaRapidityDensity (B.bankQ g false p) (B.bankQ g true p)
  have H:TendstoUniformlyOn (fun n (q:E × ℝ)=>f n q.1 q.2) (fun q:E × ℝ=>u q.1 q.2) atTop K:=
    compact_wedgeUniform K KC _ _ _ _ (B.bankFinite_uniform g G false) (B.bankFinite_uniform g G true)
      (B.bankJoint_cont g G false) (B.bankJoint_cont g G true)
  have A(n:ℕ)(p:E):Integrable (f n p) (cutMeasure a b):=
    (omega_rapidity_density_cont a b _ _ (B.bankFinite_cont g G n false p)
      (B.bankFinite_cont g G n true p)).integrableOn_compact isCompact_Icc
  have D(p:E):Integrable (u p) (cutMeasure a b):=
    (omega_rapidity_density_cont a b _ _ (compact_cut_family_fiber_cont a b (B.bankQ g false)
      (B.bankJoint_cont g G false) p) (compact_cut_family_fiber_cont a b (B.bankQ g true)
      (B.bankJoint_cont g G true) p)).integrableOn_compact isCompact_Icc
  have J:=uniform_integral_matrix a b f u H A D
  have U:UniformContinuous (fun W:Mat4=>(I/2:ℂ) • W):=
    (LipschitzWith.of_dist_le_mul (K:=‖(I/2:ℂ)‖₊) (fun x y=>by
      rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul]
      exact le_rfl)).uniformContinuous
  have V:=U.comp_tendstoUniformlyOn J
  have L(n:ℕ)(p:E): (I/2:ℂ) • (∫t,f n p t ∂cutMeasure a b)=B.momentFinite g n p:=
    (omega_moment_matrix_integral g _ _ (A n p)).symm
  have R(p:E):(I/2:ℂ) • (∫t,u p t ∂cutMeasure a b)=B.familyMoment g p:=
    (omega_moment_matrix_integral g _ _ (D p)).symm
  exact (V.congr (Eventually.of_forall (fun n p _=>L n p))).congr_right (fun p _=>R p)

#print axioms BuiltAnalyticTrials.momentFinite_uniform
end AdS5CFT4.Perturbative.QSC.MixedQ
