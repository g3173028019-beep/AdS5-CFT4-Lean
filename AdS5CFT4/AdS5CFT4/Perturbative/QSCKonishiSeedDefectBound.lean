import AdS5CFT4.Perturbative.QSCPhysicalSeedLocalBounds
import AdS5CFT4.Perturbative.QSCUpperDomainBounds

/-! Select k=16, so the actual symmetric residual has
order 33. The four physical power diagonals cost at
most 16 powers of rapidity in total, leaving a genuine
inverse-seventeenth-power normalized transfer defect.
This supplies the summability needed for the actual
upper mixed-Q construction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem KinMatrixSeed.full_normalized {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (z:ℂ)(Z:z≠0):powerNormalized kinM (kinH d) (S.full z) z=S.matrix z⁻¹:=by
  ext a i
  unfold powerNormalized
  rw [S.full_entry z Z]
  exact mul_div_cancel_left₀ _ (cpow_ne_zero_iff.mpr (Or.inl Z))

theorem KinMatrixSeed.full_det {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (z:ℂ)(Z:z≠0):det (S.full z)=det (S.matrix z⁻¹):=by
  rw [determinant_power_normalized kinM (kinH d) _ z Z
    (by rw [actual_kinM,actual_kinH,tilde_charge_sum,hat_charge_sum]),
    S.full_normalized z Z]

theorem high_full_seed_det {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(B:SeedBounds S)
    (z:ℂ)(Z:High B.radius z):det (S.full z)≠0:=by
  rw [S.full_det z (high_nonzero _ _ Z)]
  exact (B.invBound _ (high_reciprocal _ B.radius_pos _ Z)).1

theorem raw_seed_defect_bound {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(u:ℂ)(HU:High B.radius u):
    ‖S.full (u-I/2)-U (physicalPChart p u) (physicalRChart r u)*S.full (u+I/2)‖≤B.cap/‖u‖^25:=by
  have U0:‖u‖≠0:=by linarith [high_norm _ _ HU]
  have Ui:1/2<u.im:=by linarith [HU.1]
  have C0:0≤B.cap:=by linarith [B.cap_one]
  obtain ⟨_,A,C,_⟩:=kin_diag_bounds u d D E (high_norm _ _ HU)
  rw [S.physical_defect_factor u Ui (N u⁻¹)]
  calc
    _≤‖powerDiag u (fun a=> -kinM a)‖*‖u⁻¹^(2*16+1) • S.correctedResidual u⁻¹‖*‖powerDiag u (kinH d)‖:=
      physical_norm_mul3 _ _ _
    _≤‖u‖^4*((‖u‖^33)⁻¹*B.cap)*‖u‖^4:=by
      rw [norm_smul,norm_pow,norm_inv,inv_pow]
      exact mul_le_mul
        (mul_le_mul A (mul_le_mul_of_nonneg_left (B.remBound _ (high_reciprocal _ B.radius_pos _ HU)) (by positivity))
          (by positivity) (by positivity)) C (by positivity) (by positivity)
    _=_:=by field_simp [U0] <;>ring

theorem actual_seed_defect_identity {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(z:ℂ)
    (D:det (S.full z)≠0):
    normalizedDefect (physicalPChart p) (physicalRChart r) S.full z=
      -((S.full z)⁻¹*(S.full z-U (physicalPChart p (z+I/2)) (physicalRChart r (z+I/2))*S.full (z+I))):=by
  unfold normalizedDefect zTransfer
  rw [mul_sub,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr D),←Matrix.mul_assoc]
  abel

theorem actual_seed_defect_bound {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    ‖normalizedDefect (physicalPChart p) (physicalRChart r) S.full z‖≤B.cap^2/‖z‖^17:=by
  let u:=z+I/2
  have Eq:u=z+((1/2:ℝ):ℂ)*I:=by unfold u;push_cast;ring
  have V:High B.radius u:=by rw [Eq];exact high_up _ _ Z _ (by norm_num)
  have ZU:‖z‖≤‖u‖:=by rw [Eq];exact upper_up_norm z (by linarith [Z.1]) _ (by norm_num)
  have C0:0≤B.cap:=by linarith [B.cap_one]
  have Z0:0<‖z‖:=by linarith [high_norm _ _ Z]
  have Eqm:u-I/2=z:=by unfold u;ring
  have Eqp:u+I/2=z+I:=by unfold u;ring
  have H:=raw_seed_defect_bound S B D E N u V
  rw [Eqm,Eqp] at H
  have H0:det (S.full z)≠0:=high_full_seed_det S B z Z
  rw [actual_seed_defect_identity S z H0,norm_neg]
  have J:=full_seed_inverse_bound S z D E (high_norm _ _ Z)
    (B.invBound _ (high_reciprocal _ B.radius_pos _ Z)).1 B.cap
    (B.invBound _ (high_reciprocal _ B.radius_pos _ Z)).2
  calc
    _≤‖(S.full z)⁻¹‖*‖S.full z-U (physicalPChart p u) (physicalRChart r u)*S.full (z+I)‖:=norm_mul_le _ _
    _≤(B.cap*‖z‖^8)*(B.cap/‖u‖^25):=mul_le_mul J H (norm_nonneg _) (by positivity)
    _≤(B.cap*‖z‖^8)*(B.cap/‖z‖^25):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left C0 (by positivity) (pow_le_pow_left₀ (norm_nonneg _) ZU _)
    _=_:=by field_simp [Z0.ne'] <;>ring

#print axioms KinMatrixSeed.full_det
#print axioms actual_seed_defect_bound
end AdS5CFT4.Perturbative.QSC.MixedQ
