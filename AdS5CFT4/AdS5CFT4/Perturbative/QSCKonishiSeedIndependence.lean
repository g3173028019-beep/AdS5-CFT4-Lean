import AdS5CFT4.Perturbative.QSCAsymptoticJetUniqueness
import AdS5CFT4.Perturbative.QSCKonishiHighAsymptotics

/-! At the physical nonresonant Konishi charges,
any two actual normalized order-16 analytic seeds
differ only at order w^32 or higher. Their literal
unnormalized power matrices thus differ by an amount
sufficiently small to disappear in the original
ordered transfer (despite charge-power growth). -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped Matrix.Norms.Operator Topology

theorem kin_seed_difference {p r:ℂ  →  Vec4}{d:ℝ}(S T:KinMatrixSeed p r d 16)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(D:4<d)(E:d<5)(L:∀a,p 0 a*r 0 a=kinProducts d a):
    ∃G:ℂ  →  Mat4,ContinuousAt G 0 ∧ ∀w,T.matrix w-S.matrix w=w^32 • G w:=by
  classical
  have N(i:Fin 4)(n:ℕ)(N0:0<n)(N1:n<16):det (coeffOperator kinM (p 0) (r 0) (kinH d i-2*(n:ℂ)))≠0:=
    coeffOperator_det kinM (kinH d) (p 0) (r 0) (kinLeading (p 0) d)
      (kin_leading_det _ _ d D E L) (kin_leading_matrix _ _ d D E L) _
      (kinH_even_nonresonant d D E n N0 i)
  have A(i:Fin 4):∃G:ℂ  →  Vec4,EvenAnalytic G ∧
      ∀w a,(T.colSeeds i).B w a-(S.colSeeds i).B w a=w^32*G w a:=by
    simpa using seed_difference_to_order (T.colSeeds i) (S.colSeeds i) P R (N i) 15 (by decide)
  choose G GA J using A
  let W:ℂ  →  Mat4:=fun w a i => G i w a
  have C:ContinuousAt W 0:=by
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro i
    exact ((GA i).2 a).continuousAt
  refine ⟨W,C,?_⟩
  intro w
  ext a i
  exact J i w a

theorem full_seed_difference {p r:ℂ  →  Vec4}{d:ℝ}(S T:KinMatrixSeed p r d 16)(G:ℂ  →  Mat4)
    (J:∀w,T.matrix w-S.matrix w=w^32 • G w)(z:ℂ):
    T.full z-S.full z=powerDiag z (fun a =>  -kinM a)*(z⁻¹^32 • G z⁻¹)*powerDiag z (kinH d):=by
  unfold KinMatrixSeed.full
  rw [←sub_mul,←mul_sub,J]

theorem full_seed_difference_bound {p r:ℂ  →  Vec4}{d:ℝ}(S T:KinMatrixSeed p r d 16)(G:ℂ  →  Mat4)
    (J:∀w,T.matrix w-S.matrix w=w^32 • G w)(D:4<d)(E:d<5)(z:ℂ)(Z:1≤‖z‖)
    (K:ℝ)(B:‖G z⁻¹‖≤K):‖T.full z-S.full z‖≤K/‖z‖^24:=by
  have K0:0≤K:=(norm_nonneg _).trans B
  have Z0:‖z‖≠0:=by linarith
  obtain ⟨_,A,C,_⟩:=kin_diag_bounds z d D E Z
  rw [full_seed_difference S T G J z]
  calc
    _≤‖powerDiag z (fun a =>  -kinM a)‖*‖z⁻¹^32 • G z⁻¹‖*‖powerDiag z (kinH d)‖:=physical_norm_mul3 _ _ _
    _≤‖z‖^4*((‖z‖^32)⁻¹*K)*‖z‖^4:=by
      have L:‖z⁻¹^32 • G z⁻¹‖≤(‖z‖^32)⁻¹*K:=by
        rw [norm_smul,norm_pow,norm_inv,inv_pow]
        exact mul_le_mul_of_nonneg_left B (by positivity)
      exact mul_le_mul (mul_le_mul A L (norm_nonneg _) (by positivity)) C (by positivity) (by positivity)
    _=_:=by field_simp [Z0] <;>ring

theorem full_seed_relative_bound {p r:ℂ  →  Vec4}{d:ℝ}(S T:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (G:ℂ  →  Mat4)(J:∀w,T.matrix w-S.matrix w=w^32 • G w)(D:4<d)(E:d<5)
    (z:ℂ)(Z:High B.radius z)(K:ℝ)(H:‖G z⁻¹‖≤K):
    ‖(S.full z)⁻¹*T.full z-1‖≤B.cap*K/‖z‖^16:=by
  have K0:0≤K:=(norm_nonneg _).trans H
  have C0:0≤B.cap:=by linarith [B.cap_one]
  have Z0:=high_norm _ _ Z
  have Z1:‖z‖≠0:=by linarith
  obtain ⟨N,C⟩:=B.invBound z⁻¹ (high_reciprocal _ B.radius_pos _ Z)
  have A:=full_seed_inverse_bound S z D E Z0 N B.cap C
  have J0:(S.full z)⁻¹*T.full z-1=(S.full z)⁻¹*(T.full z-S.full z):=by
    rw [mul_sub,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (high_full_seed_det S B z Z))]
  rw [J0]
  calc
    _≤‖(S.full z)⁻¹‖*‖T.full z-S.full z‖:=norm_mul_le _ _
    _≤B.cap*‖z‖^8*(K/‖z‖^24):=
      mul_le_mul A (full_seed_difference_bound S T G J D E z Z0 K H) (norm_nonneg _) (by positivity)
    _=_:=by field_simp [Z1] <;>ring

#print axioms kin_seed_difference
#print axioms full_seed_relative_bound
end AdS5CFT4.Perturbative.QSC.MixedQ
