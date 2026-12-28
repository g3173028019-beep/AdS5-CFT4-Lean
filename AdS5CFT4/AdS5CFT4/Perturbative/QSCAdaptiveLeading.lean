import AdS5CFT4.Perturbative.QSCAdaptiveOrdered

/-! The adaptive increased seed order exactly pays
the charge-power normalization cost. The true
physical normalized error again decays like |z|^-7,
uniformly in height for each fixed admissible Δ. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
theorem adaptive_normalized_difference {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (z:ℂ)(Z:z≠0):
    powerNormalized kinM (kinH d) (S.adaptiveQ z) z-S.matrix z⁻¹=
      S.matrix z⁻¹*powerDiag z (kinH d)*(orderedLimit (S.adaptiveDefects z)-1)*powerDiag z (fun a=> -kinH d a):=by
  rw [normalized_as_diagonals kinM (kinH d) _ z Z]
  unfold KinMatrixSeed.adaptiveQ builtQ KinMatrixSeed.full
  let A:=powerDiag z kinM
  let A':=powerDiag z (fun a=> -kinM a)
  let H:=powerDiag z (kinH d)
  let H':=powerDiag z (fun a=> -kinH d a)
  let B:=S.matrix z⁻¹
  let L:=orderedLimit (S.adaptiveDefects z)
  change A*(A'*B*H*L)*H'-B=B*H*(L-1)*H'
  have X:A*A'=1:=(powerDiag_inverse z kinM Z).1
  have Y:H*H'=1:=(powerDiag_inverse z (kinH d) Z).1
  rw [←Matrix.mul_assoc A,←Matrix.mul_assoc A,←Matrix.mul_assoc A,X,one_mul]
  rw [mul_sub,sub_mul,mul_one,Matrix.mul_assoc B H H',Y,mul_one]


theorem adaptive_normalized_error {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    ‖powerNormalized kinM (kinH d) (S.adaptiveQ z) z-S.matrix z⁻¹‖≤
      B.cap*Real.exp (B.cap^2*majorMass)*(B.cap^2*majorMass)/‖z‖^7:=by
  rw [adaptive_normalized_difference S z (high_nonzero _ _ Z)]
  obtain ⟨_,_,A,C⟩:=kin_adaptive_diag z d q D Q (high_norm _ _ Z)
  have Z0:0<‖z‖:=by linarith [high_norm _ _ Z]
  have C0:0≤B.cap:=by linarith [B.cap_one]
  have H:=adaptive_ordered_close S B D Q N z Z
  have M:=majorMass_nonneg
  calc
    _≤‖S.matrix z⁻¹*powerDiag z (kinH d)‖*‖orderedLimit (S.adaptiveDefects z)-1‖*‖powerDiag z (fun a=> -kinH d a)‖:=physical_norm_mul3 _ _ _
    _≤(B.cap*‖z‖^q)*(Real.exp (B.cap^2*majorMass)*(B.cap^2*majorMass/‖z‖^(2*q+7)))*‖z‖^q:=by
      have U:= (norm_mul_le (S.matrix z⁻¹) (powerDiag z (kinH d))).trans
        (mul_le_mul (B.seedBound _ (high_reciprocal _ B.radius_pos _ Z)) A (norm_nonneg _) C0)
      exact mul_le_mul (mul_le_mul U H (norm_nonneg _) (by positivity)) C (by positivity) (by positivity)
    _=_:=by
      rw [show (2*q+7)=q+q+7 by omega,pow_add,pow_add]
      field_simp [Z0.ne'] <;>ring

theorem adaptive_leading {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}(S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(Q:ChargeCap d q)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    Tendsto (fun n:ℕ=>powerNormalized kinM (kinH d) (S.adaptiveQ (rising z n)) (rising z n))
      atTop (𝓝 (kinLeading (p 0) d)):=by
  let K:=B.cap*Real.exp (B.cap^2*majorMass)*(B.cap^2*majorMass)
  let F:=fun n:ℕ=>powerNormalized kinM (kinH d) (S.adaptiveQ (rising z n)) (rising z n)
  let G:=fun n:ℕ=>S.matrix (rising z n)⁻¹
  have H:∀n:ℕ,‖F n-G n‖≤K/‖rising z n‖^7:=
    fun n=>adaptive_normalized_error S B D Q N _ (high_rising _ _ Z n)
  have T:Tendsto (fun n:ℕ=>K/‖rising z n‖^7) atTop (𝓝 0):=by
    have V:=((vertical_inverse_tendsto z B.radius Z).norm.pow 7).const_mul K
    simpa only [norm_inv,norm_zero,zero_pow (by decide:7≠0),mul_zero,inv_pow,div_eq_mul_inv] using V
  have J:Tendsto (fun n:ℕ=>F n-G n) atTop (𝓝 (0:Mat4)):=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) H T)
  have W:Tendsto G atTop (𝓝 (S.matrix 0)):=S.matrix_continuousAt.tendsto.comp (vertical_inverse_tendsto z B.radius Z)
  have V:=J.add W
  rw [S.leading,zero_add] at V
  apply V.congr
  intro n
  exact sub_add_cancel (F n) (G n)

#print axioms adaptive_normalized_error
#print axioms adaptive_leading
end AdS5CFT4.Perturbative.QSC.MixedQ
