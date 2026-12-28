import AdS5CFT4.Perturbative.QSCPhysicalSeedResidual
import AdS5CFT4.Perturbative.QSCPhysicalSeedNorm

/-! The actual finite-order normalized seed, its inverse
and its genuine corrected remainder are uniformly
bounded in a common disk about infinite rapidity.
The radius and bounds are derived from real analytic
data and the actual nondegenerate leading matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter Set Metric
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem KinMatrixSeed.matrix_continuousAt {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k):
    ContinuousAt S.matrix 0:=by
  apply continuousAt_pi.mpr
  intro a
  apply continuousAt_pi.mpr
  intro i
  exact (S.matrix_analytic a i).continuousAt

theorem KinMatrixSeed.corrected_analytic {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(a i:Fin 4):
    AnalyticAt ℂ (fun w=>S.correctedResidual w a i) 0:=by
  unfold KinMatrixSeed.correctedResidual
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,vecMulVec_apply,Fin.sum_univ_four]
  have A (a i:Fin 4):AnalyticAt ℂ (fun w=>S.residual w a i) 0:=S.residue_analytic a i
  have B (a:Fin 4):AnalyticAt ℂ (fun w=>p w a) 0:=P.2 a
  have D (a:Fin 4):AnalyticAt ℂ (fun w=>r w a) 0:=R.2 a
  fun_prop

theorem KinMatrixSeed.corrected_continuousAt {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (P:EvenAnalytic p)(R:EvenAnalytic r):ContinuousAt S.correctedResidual 0:=by
  apply continuousAt_pi.mpr
  intro a
  apply continuousAt_pi.mpr
  intro i
  exact (S.corrected_analytic P R a i).continuousAt

structure SeedBounds {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k) where
  radius:ℝ
  radius_pos:0<radius
  cap:ℝ
  cap_one:1≤cap
  invBound:∀w:ℂ,‖w‖<radius→det (S.matrix w)≠0 ∧ ‖(S.matrix w)⁻¹‖≤cap
  seedBound:∀w:ℂ,‖w‖<radius→‖S.matrix w‖≤cap
  remBound:∀w:ℂ,‖w‖<radius→‖S.correctedResidual w‖≤cap
  analyticB:∀w:ℂ,‖w‖<radius→∀a i,AnalyticAt ℂ (fun z=>S.matrix z a i) w
  analyticP:∀w:ℂ,‖w‖<radius→∀a,AnalyticAt ℂ (fun z=>p z a) w
  analyticR:∀w:ℂ,‖w‖<radius→∀a,AnalyticAt ℂ (fun z=>r z a) w

theorem seed_bounds_exist {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(D:4<d)(E:d<5)
    (C:∀a,p 0 a*r 0 a=kinProducts d a):Nonempty (SeedBounds S):=by
  have Z:det (S.matrix 0)≠0:=by rw [S.leading];exact kin_leading_det _ _ d D E C
  have A:=S.matrix_continuousAt
  have B:=S.corrected_continuousAt P R
  have M:ContinuousAt (fun Q:Mat4=>Q⁻¹) (S.matrix 0):=by
    apply continuousAt_matrix_inv
    simp only [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ Z
  have I0:ContinuousAt (fun w=>(S.matrix w)⁻¹) 0:=M.comp A
  have L:∀ᶠ w in 𝓝 (0:ℂ),det (S.matrix w)≠0:=
    (continuous_id.matrix_det.continuousAt.comp A).eventually_ne Z
  let K:=‖S.matrix 0‖+‖(S.matrix 0)⁻¹‖+‖S.correctedResidual 0‖+1
  have K1:1≤K:=by dsimp [K];linarith [norm_nonneg (S.matrix 0),norm_nonneg ((S.matrix 0)⁻¹),norm_nonneg (S.correctedResidual 0)]
  have K2:‖S.matrix 0‖<K:=by dsimp [K]; linarith [norm_nonneg ((S.matrix 0)⁻¹),norm_nonneg (S.correctedResidual 0)]
  have K3:‖(S.matrix 0)⁻¹‖<K:=by dsimp [K];linarith [norm_nonneg (S.matrix 0),norm_nonneg (S.correctedResidual 0)]
  have K4:‖S.correctedResidual 0‖<K:=by dsimp [K];linarith [norm_nonneg (S.matrix 0),norm_nonneg ((S.matrix 0)⁻¹)]
  have C0:∀ᶠ w in 𝓝 (0:ℂ),‖S.matrix w‖<K:=A.norm.eventually_lt continuousAt_const K2
  have C1:∀ᶠ w in 𝓝 (0:ℂ),‖(S.matrix w)⁻¹‖<K:=I0.norm.eventually_lt continuousAt_const K3
  have C2:∀ᶠ w in 𝓝 (0:ℂ),‖S.correctedResidual w‖<K:=B.norm.eventually_lt continuousAt_const K4
  have H0:∀ᶠ w in 𝓝 (0:ℂ),∀a i,AnalyticAt ℂ (fun z=>S.matrix z a i) w:=
    Filter.eventually_all.mpr (fun a=>Filter.eventually_all.mpr (fun i=>(S.matrix_analytic a i).eventually_analyticAt))
  have H1:∀ᶠ w in 𝓝 (0:ℂ),∀a,AnalyticAt ℂ (fun z=>p z a) w:=
    Filter.eventually_all.mpr (fun a=>(P.2 a).eventually_analyticAt)
  have H2:∀ᶠ w in 𝓝 (0:ℂ),∀a,AnalyticAt ℂ (fun z=>r z a) w:=
    Filter.eventually_all.mpr (fun a=>(R.2 a).eventually_analyticAt)
  have HE:∀ᶠ w in 𝓝 (0:ℂ),det (S.matrix w)≠0 ∧
      ‖(S.matrix w)⁻¹‖≤K ∧ ‖S.matrix w‖≤K ∧ ‖S.correctedResidual w‖≤K ∧
      (∀a i,AnalyticAt ℂ (fun z=>S.matrix z a i) w) ∧
      (∀a,AnalyticAt ℂ (fun z=>p z a) w) ∧ (∀a,AnalyticAt ℂ (fun z=>r z a) w):=by
    filter_upwards [L,C0,C1,C2,H0,H1,H2] with w l c0 c1 c2 h0 h1 h2
    exact ⟨l,c1.le,c0.le,c2.le,h0,h1,h2⟩
  obtain ⟨ρ,ρ0,H⟩:=Metric.mem_nhds_iff.mp HE
  have J(w:ℂ)(W:‖w‖<ρ):w∈ball (0:ℂ) ρ:=by simpa [mem_ball,dist_eq_norm] using W
  refine ⟨⟨ρ,ρ0,K,K1,?_,?_,?_,?_,?_,?_⟩⟩
  · intro w W
    exact ⟨(H (J w W)).1,(H (J w W)).2.1⟩
  · intro w W; exact (H (J w W)).2.2.1
  · intro w W; exact (H (J w W)).2.2.2.1
  · intro w W; exact (H (J w W)).2.2.2.2.1
  · intro w W; exact (H (J w W)).2.2.2.2.2.1
  · intro w W; exact (H (J w W)).2.2.2.2.2.2

#print axioms seed_bounds_exist
end AdS5CFT4.Perturbative.QSC.MixedQ
