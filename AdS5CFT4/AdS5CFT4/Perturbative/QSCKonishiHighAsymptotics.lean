import AdS5CFT4.Perturbative.QSCKonishiHighNormalization

/-! Genuine physical large rapidity limit of the
constructed normalized mixed matrix and uniqueness
with the specified actual seed normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem high_actual_leading {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    Tendsto (fun n:ℕ=>powerNormalized kinM (kinH d) (S.highQ (rising z n)) (rising z n))
      atTop (𝓝 (kinLeading (p 0) d)):=by
  let K:=B.cap*Real.exp (B.cap^2*majorMass)*(B.cap^2*majorMass)
  let F:=fun n:ℕ=>powerNormalized kinM (kinH d) (S.highQ (rising z n)) (rising z n)
  let G:=fun n:ℕ=>S.matrix (rising z n)⁻¹
  have H:∀n:ℕ,‖F n-G n‖≤K/‖rising z n‖^7:=
    fun n=>high_normalized_error_bound S B D E N _ (high_rising _ _ Z n)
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

theorem regular_backward_identity(P R:ℂ→Vec4)(q:ℂ→Mat4)(z:ℂ)
    (H:∀n,q (rising z n)=zTransfer P R (rising z n)*q (rising z n+I))(n:ℕ):
    q z=zChain P R z n*q (rising z n):=by
  induction n with
  | zero =>simp [zChain,rising_zero]
  | succ n ih =>
    rw [zChain,Matrix.mul_assoc,rising_succ]
    rw [←H n]
    exact ih

theorem high_normalized_unique {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(q:ℂ→Mat4)(z:ℂ)(Z:High B.radius z)
    (Q:∀n,q (rising z n)=zTransfer (physicalPChart p) (physicalRChart r) (rising z n)*q (rising z n+I))
    (L:Tendsto (fun n:ℕ=>(S.full (rising z n))⁻¹*q (rising z n)) atTop (𝓝 1)):
    q z=S.highQ z:=by
  have H:= (high_finite_iterate_limit S B D E N z Z).mul L
  rw [mul_one] at H
  have J:Tendsto (fun _:ℕ=>q z) atTop (𝓝 (S.highQ z)):=by
    apply H.congr
    intro n
    change (zChain (physicalPChart p) (physicalRChart r) z n*S.full (rising z n))*
      ((S.full (rising z n))⁻¹*q (rising z n))=q z
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (S.full _),mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (high_full_seed_det S B _ (high_rising _ z Z n))),one_mul]
    exact (regular_backward_identity _ _ q z Q n).symm
  exact tendsto_nhds_unique tendsto_const_nhds J

#print axioms high_actual_leading
#print axioms high_normalized_unique
end AdS5CFT4.Perturbative.QSC.MixedQ
