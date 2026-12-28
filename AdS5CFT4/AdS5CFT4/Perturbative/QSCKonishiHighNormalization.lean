import AdS5CFT4.Perturbative.QSCKonishiHighExistence
import AdS5CFT4.Perturbative.QSCOrderedUniformLimit

/-! The actual mixed-Q solution constructed by the
ordered transfer has the correct physical normalized
leading basis, not just a convergent absolute matrix.
The residual tail decays as |z|^-15 before the two
AdS power factors, leaving |z|^-7 after normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Real Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

def majorMass:ℝ:=∑'n,towerMajor n
theorem majorMass_nonneg:0≤majorMass:=tsum_nonneg towerMajor_nonneg

theorem high_ordered_close {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    ‖orderedLimit (S.defects z)-1‖≤Real.exp (B.cap^2*majorMass)*(B.cap^2*majorMass/‖z‖^15):=by
  have H:=actual_orbit_defect_summable S B D E N z Z
  have Z0:0<‖z‖:=by linarith [high_norm _ _ Z]
  have L:=H.tsum_le_tsum (actual_orbit_defect_refined S B D E N z Z) (towerMajor_sum.mul_left _)
  rw [tsum_mul_left] at L
  have T:(∑'n,‖S.defects z n‖)≤B.cap^2*majorMass/‖z‖^15:=by
    unfold majorMass
    convert L using 1 <;>ring
  have U:(∑'n,‖S.defects z n‖)≤B.cap^2*majorMass:=
    T.trans (div_le_self (mul_nonneg (sq_nonneg _) majorMass_nonneg) (one_le_pow₀ (high_norm _ _ Z)))
  exact (ordered_close_identity _ H).trans (mul_le_mul (Real.exp_le_exp.mpr U) T (tsum_nonneg (fun _=>norm_nonneg _)) (Real.exp_nonneg _))

theorem normalized_as_diagonals(m h:Vec4)(Q:Mat4)(z:ℂ)(Z:z≠0):
    powerNormalized m h Q z=powerDiag z m*Q*powerDiag z (fun i=> -h i):=by
  ext a i
  unfold powerNormalized powerDiag
  rw [mul_diagonal,diagonal_mul]
  have E:z^(m a)*z^(-h i)=(z^(h i-m a))⁻¹:=by
    rw [←cpow_add _ _ Z,←cpow_neg,show m a+ -h i= -(h i-m a) by ring]
  rw [div_eq_mul_inv,←E]
  ring

theorem high_normalized_difference {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)
    (z:ℂ)(Z:z≠0):
    powerNormalized kinM (kinH d) (S.highQ z) z-S.matrix z⁻¹=
      S.matrix z⁻¹*powerDiag z (kinH d)*(orderedLimit (S.defects z)-1)*powerDiag z (fun a=> -kinH d a):=by
  rw [normalized_as_diagonals kinM (kinH d) _ z Z]
  unfold KinMatrixSeed.highQ builtQ KinMatrixSeed.full
  let A:=powerDiag z kinM
  let A':=powerDiag z (fun a=> -kinM a)
  let H:=powerDiag z (kinH d)
  let H':=powerDiag z (fun a=> -kinH d a)
  let B:=S.matrix z⁻¹
  let L:=orderedLimit (S.defects z)
  change A*(A'*B*H*L)*H'-B=B*H*(L-1)*H'
  have X:A*A'=1:=(powerDiag_inverse z kinM Z).1
  have Y:H*H'=1:=(powerDiag_inverse z (kinH d) Z).1
  rw [←Matrix.mul_assoc A,←Matrix.mul_assoc A,←Matrix.mul_assoc A,X,one_mul]
  rw [mul_sub,sub_mul,mul_one,Matrix.mul_assoc B H H',Y,mul_one]

theorem high_normalized_error_bound {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    ‖powerNormalized kinM (kinH d) (S.highQ z) z-S.matrix z⁻¹‖≤
      B.cap*Real.exp (B.cap^2*majorMass)*(B.cap^2*majorMass)/‖z‖^7:=by
  rw [high_normalized_difference S z (high_nonzero _ _ Z)]
  obtain ⟨_,_,A,C⟩:=kin_diag_bounds z d D E (high_norm _ _ Z)
  have Z0:0<‖z‖:=by linarith [high_norm _ _ Z]
  have C0:0≤B.cap:=by linarith [B.cap_one]
  have H:=high_ordered_close S B D E N z Z
  have M:=majorMass_nonneg
  calc
    _≤‖S.matrix z⁻¹*powerDiag z (kinH d)‖*‖orderedLimit (S.defects z)-1‖*‖powerDiag z (fun a=> -kinH d a)‖:=physical_norm_mul3 _ _ _
    _≤(B.cap*‖z‖^4)*(Real.exp (B.cap^2*majorMass)*(B.cap^2*majorMass/‖z‖^15))*‖z‖^4:=by
      have U:= (norm_mul_le (S.matrix z⁻¹) (powerDiag z (kinH d))).trans
        (mul_le_mul (B.seedBound _ (high_reciprocal _ B.radius_pos _ Z)) A (norm_nonneg _) C0)
      exact mul_le_mul (mul_le_mul U H (norm_nonneg _) (by positivity)) C (by positivity) (by positivity)
    _=_:=by field_simp [Z0.ne'] <;>ring

#print axioms high_ordered_close
#print axioms high_normalized_error_bound
end AdS5CFT4.Perturbative.QSC.MixedQ
