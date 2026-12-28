import AdS5CFT4.Perturbative.QSCAdaptivePowerBound
import AdS5CFT4.Perturbative.QSCKonishiHighNormalization

/-! Actual adaptive-height ordered transfer exists for
the nonlinear trial source at any noninteger physical
dimension. The convergent majorant is still the same
summable vertical tower; its refined exponent tracks
the increased charge power rather than truncating it. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology

def KinMatrixSeed.adaptiveDefects {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(z:ℂ)(n:ℕ):Mat4:=
  defectOrbit (physicalPChart p) (physicalRChart r) S.full z n

def KinMatrixSeed.adaptiveQ {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(z:ℂ):Mat4:=
  builtQ (physicalPChart p) (physicalRChart r) S.full z

theorem adaptive_orbit_refined {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z)(n:ℕ):
    ‖S.adaptiveDefects z n‖≤(B.cap^2/‖z‖^(2*q+7))*towerMajor n:=by
  have H:=adaptive_defect_bound S B D Q N (rising z n) (high_rising _ _ Z n)
  obtain ⟨A,C⟩:=high_rising_bound _ z Z n
  have Z0:0<‖z‖:=by linarith [high_norm _ _ Z]
  calc
    ‖S.adaptiveDefects z n‖≤B.cap^2/‖rising z n‖^(2*q+9):=H
    _≤B.cap^2/(‖z‖^(2*q+7)*(1+(n:ℝ))^2):=by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [show ‖rising z n‖^(2*q+9)=‖rising z n‖^(2*q+7)*‖rising z n‖^2 by rw [←pow_add]]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) A _) (pow_le_pow_left₀ (by positivity) C _)
        (by positivity) (by positivity)
    _=_:=by unfold towerMajor;field_simp [Z0.ne'] <;>ring

theorem adaptive_orbit_uniform {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z)(n:ℕ):
    ‖S.adaptiveDefects z n‖≤B.cap^2*towerMajor n:=
  (adaptive_orbit_refined S B D Q N z Z n).trans
    (mul_le_mul_of_nonneg_right
      (div_le_self (sq_nonneg _) (one_le_pow₀ (high_norm _ _ Z))) (towerMajor_nonneg n))

theorem adaptive_orbit_summable {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    Summable (fun n=>‖S.adaptiveDefects z n‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (adaptive_orbit_uniform S B D Q N z Z)
    (towerMajor_sum.mul_left _)

theorem adaptive_finite_limit {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    Tendsto (fun n=>zChain (physicalPChart p) (physicalRChart r) z n*S.full (rising z n))
      atTop (𝓝 (S.adaptiveQ z)):=
  actual_finite_transport_limit (physicalPChart p) (physicalRChart r) S.full z
    (fun n=>high_full_seed_det S B _ (high_rising _ _ Z n)) (adaptive_orbit_summable S B D Q N z Z)

theorem adaptive_transport {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    S.adaptiveQ z=U (physicalPChart p (z+I/2)) (physicalRChart r (z+I/2))*S.adaptiveQ (z+I):=
  actual_builtQ_transport _ _ _ _ (high_full_seed_det S B z Z) (adaptive_orbit_summable S B D Q N z Z)

theorem adaptive_determinant {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    det (S.adaptiveQ z)=det (kinLeading (p 0) d):=by
  apply actual_builtQ_det (physicalPChart p) (physicalRChart r) S.full z
    (fun n=>high_full_seed_det S B _ (high_rising _ _ Z n))
    (adaptive_orbit_summable S B D Q N z Z)
  · intro n
    have L:High B.radius (rising z n+I/2):=by
      rw [show rising z n+I/2=rising z n+((1/2:ℝ):ℂ)*I by push_cast;ring]
      exact high_up _ _ (high_rising _ _ Z n) _ (by norm_num)
    exact physical_null_factor _ _ _ (high_nonzero _ _ L) (N _)
  · have H:=S.matrix_continuousAt.tendsto.comp (vertical_inverse_tendsto z B.radius Z)
    have C:Continuous (fun M:Mat4=>det M):=continuous_id.matrix_det
    have J:=C.continuousAt.tendsto.comp H
    rw [S.leading] at J
    apply J.congr
    intro n
    exact (S.full_det _ (high_nonzero _ _ (high_rising _ _ Z n))).symm

theorem adaptive_ordered_close {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    ‖orderedLimit (S.adaptiveDefects z)-1‖≤
      Real.exp (B.cap^2*majorMass)*(B.cap^2*majorMass/‖z‖^(2*q+7)):=by
  have H:=adaptive_orbit_summable S B D Q N z Z
  have Z0:0<‖z‖:=by linarith [high_norm _ _ Z]
  have L:=H.tsum_le_tsum (adaptive_orbit_refined S B D Q N z Z) (towerMajor_sum.mul_left _)
  rw [tsum_mul_left] at L
  have T:(∑'n,‖S.adaptiveDefects z n‖)≤B.cap^2*majorMass/‖z‖^(2*q+7):=by
    unfold majorMass
    convert L using 1 <;>ring
  have U:(∑'n,‖S.adaptiveDefects z n‖)≤B.cap^2*majorMass:=
    T.trans (div_le_self (mul_nonneg (sq_nonneg _) majorMass_nonneg) (one_le_pow₀ (high_norm _ _ Z)))
  exact (ordered_close_identity _ H).trans (mul_le_mul (Real.exp_le_exp.mpr U) T (tsum_nonneg (fun _=>norm_nonneg _)) (Real.exp_nonneg _))

#print axioms adaptive_orbit_summable
#print axioms adaptive_determinant
#print axioms adaptive_ordered_close
end AdS5CFT4.Perturbative.QSC.MixedQ
