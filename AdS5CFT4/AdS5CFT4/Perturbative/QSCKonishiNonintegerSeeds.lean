import AdS5CFT4.Perturbative.QSCKonishiNonintegerCharges
import AdS5CFT4.Perturbative.QSCPhysicalSeedLocalBounds

/-! Use the actual all-order finite even recursion at
arbitrary noninteger physical dimensions. Existing
local analytic seed estimates require only actual
nonzero leading determinant, now proven on this
larger physical domain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter Metric
open scoped Topology Matrix.Norms.Operator

theorem kin_col_homogeneous_all(A R:Vec4)(d:ℝ)(D:4<d)(P:∀a,A a*R a=kinProducts d a)(i:Fin 4):
    coeffOperator kinM A R (kinH d i)*ᵥ(kinLeading A d).col i=0:=by
  have H:=leading_cols_eigen kinM (kinH d) A R (kinLeading A d) (kin_leading_matrix_all A R d D P) i
  change exponentMatrix kinM A R*ᵥ(kinLeading A d).col i=(kinH d i) • (kinLeading A d).col i at H
  ext a
  unfold coeffOperator
  rw [sub_mulVec,H,Pi.sub_apply]
  change (diagonal (fun _:Fin 4=>kinH d i)*ᵥ(kinLeading A d).col i) a-((kinH d i) • (kinLeading A d).col i) a=0
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul,sub_self]

theorem kin_matrix_seeds_all(p r:ℂ→Vec4)(d:ℝ)(D:4<d)(J:NonintegerDim d)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(H:∀a,p 0 a*r 0 a=kinProducts d a)(n:ℕ):
    Nonempty (KinMatrixSeed p r d (n+1)):=by
  classical
  refine ⟨⟨fun i=>Classical.choice ?_⟩⟩
  exact seed_arbitrary_orders p r kinM (kinH d) (kinLeading (p 0) d) (kinH d i)
    ((kinLeading (p 0) d).col i) P R (kin_leading_det_all _ _ d D H)
    (kin_leading_matrix_all _ _ d D H) (kin_col_homogeneous_all _ _ d D H i)
    (fun k K j=>kinH_even_nonresonant_all d D J k K i j) n
theorem seed_bounds_from_det {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(Z:det (S.matrix 0)≠0):Nonempty (SeedBounds S):=by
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

#print axioms kin_matrix_seeds_all
#print axioms seed_bounds_from_det
end AdS5CFT4.Perturbative.QSC.MixedQ
