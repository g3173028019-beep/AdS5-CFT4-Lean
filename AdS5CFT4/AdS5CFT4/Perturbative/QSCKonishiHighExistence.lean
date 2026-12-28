import AdS5CFT4.Perturbative.QSCKonishiOrbitSummability

/-! Actual high-upper-half-plane mixed-Q solution for
charge-compatible even analytic Konishi P data. The
infinite transfer now exists with its error hypothesis
discharged by the previously constructed finite-order
physical seed. Its determinant is that of the explicit
physical common leading basis, not an assumed value. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

def KinMatrixSeed.highQ {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(z:ℂ):Mat4:=
  builtQ (physicalPChart p) (physicalRChart r) S.full z

theorem high_finite_iterate_limit {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    Tendsto (fun n=>zChain (physicalPChart p) (physicalRChart r) z n*S.full (rising z n))
      atTop (𝓝 (S.highQ z)):=
  actual_finite_transport_limit (physicalPChart p) (physicalRChart r) S.full z
    (fun n=>high_full_seed_det S B _ (high_rising _ _ Z n)) (actual_orbit_defect_summable S B D E N z Z)

theorem high_actual_transport {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    S.highQ z=U (physicalPChart p (z+I/2)) (physicalRChart r (z+I/2))*S.highQ (z+I):=
  actual_builtQ_transport _ _ _ _ (high_full_seed_det S B z Z) (actual_orbit_defect_summable S B D E N z Z)

theorem high_actual_determinant {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    det (S.highQ z)=det (kinLeading (p 0) d):=by
  apply actual_builtQ_det (physicalPChart p) (physicalRChart r) S.full z
    (fun n=>high_full_seed_det S B _ (high_rising _ _ Z n))
    (actual_orbit_defect_summable S B D E N z Z)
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
    change det (S.matrix (rising z n)⁻¹)=_
    exact (S.full_det _ (high_nonzero _ _ (high_rising _ _ Z n))).symm

theorem high_actual_nonsingular {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(P:∀a,p 0 a*r 0 a=kinProducts d a)
    (z:ℂ)(Z:High B.radius z):det (S.highQ z)≠0:=by
  rw [high_actual_determinant S B D E N z Z]
  exact kin_leading_det _ _ d D E P

#print axioms high_finite_iterate_limit
#print axioms high_actual_transport
#print axioms high_actual_nonsingular
end AdS5CFT4.Perturbative.QSC.MixedQ
