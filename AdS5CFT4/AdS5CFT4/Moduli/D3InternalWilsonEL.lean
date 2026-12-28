import AdS5CFT4.Moduli.D3InternalWilsonProfile

/-! Actual Euler--Lagrange evolution for the connected static
Maldacena loop saddle, including radial position variation and the
tangent variation in all five sphere directions. The angle chart
continues through the ordinary smooth turning point. No extremal-area
minimization across competing disconnected or other topologies is
claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.InternalWilson
open Real Filter Causal
open scoped Topology

theorem den_jet {a : ℝ} (ha : 0 ≤ a) (φ : ℝ) :
    HasDerivAt (den a) (a*sin φ*cos φ/den a φ) φ := by
  have J := (((hasDerivAt_sin φ).pow 2).const_mul a).const_add 1
  have D := J.sqrt (show 1+a*sin φ^2 ≠ 0 by positivity)
  apply D.congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change a*(2*sin φ*cos φ)/(2*den a φ) = a*sin φ*cos φ/den a φ
  field_simp [(den_pos ha φ).ne']
  <;>ring

theorem actual_x_EL {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z)
    (L φ : ℝ) (sp : 0 < sin φ) :
    HasDerivAt (fun t ↦ pX L (zPos Z t) (xVel a Z t) (zVel Z t) (angleVel a t)) 0 φ := by
  apply (hasDerivAt_const φ (L^2*sqrt a/Z^2)).congr_of_eventuallyEq
  filter_upwards [continuous_sin.continuousAt.eventually_const_lt sp] with t ht
  exact actual_x_momentum ha ha1 Zp L t ht

theorem actual_theta_EL {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z)
    (L φ : ℝ) :
    HasDerivAt (fun t ↦ pTheta L (zPos Z t) (xVel a Z t) (zVel Z t) (angleVel a t)) 0 φ := by
  simp_rw [actual_angle_momentum ha ha1 Zp]
  exact hasDerivAt_const _ _

theorem actual_radial_EL {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z)
    (L φ : ℝ) (sp : 0 < sin φ) :
    HasDerivAt (fun t ↦ pZ L (zPos Z t) (xVel a Z t) (zVel Z t) (angleVel a t))
      (zForce L (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ)) φ := by
  simp_rw [actual_z_momentum ha ha1 Zp]
  rw [actual_force_value ha ha1 Zp L φ sp]
  have C := (hasDerivAt_cos φ).mul (den_jet ha φ)
  have S := (hasDerivAt_sin φ).pow 2
  have H := (C.div S (pow_ne_zero 2 sp.ne')).const_mul (L^2/Z^2)
  apply H.congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  congr 1
  have Tr:=sin_sq_add_cos_sq φ
  have D:=den_sq ha φ
  have dn:den a φ≠0:=(den_pos ha φ).ne'
  have N : ((-sin φ*den a φ^2+a*sin φ*cos φ^2)*sin φ^2-
      cos φ*den a φ^2*(2*sin φ*cos φ)) = sin φ*(-2+(1-a)*sin φ^2) := by
    rw [D]
    linear_combination -sin φ*(2+a*sin φ^2)*Tr
  calc
    _ = ((-sin φ*den a φ^2+a*sin φ*cos φ^2)*sin φ^2-
      cos φ*den a φ^2*(2*sin φ*cos φ))/(sin φ^4*den a φ) := by
        field_simp [sp.ne',dn] <;>ring
    _ = _ := by rw [N];field_simp [sp.ne',dn] <;>ring

/-- True S5 conjugate vector, not merely its great-circle component. -/
def sphereMomentum (B : OrthoPair) (L a Z φ : ℝ) : D3Transverse :=
  (L^2/speed (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ)) •
    angleTangent B (anglePos a φ) (angleVel a φ)

theorem sphereMomentum_exact (B : OrthoPair) {a Z : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (Zp : 0 < Z) (L φ : ℝ) :
    sphereMomentum B L a Z φ =
      (L^2*sqrt (1-a)/Z) • circleV B 1 (anglePos a φ) := by
  unfold sphereMomentum angleTangent
  rw [smul_smul,actual_speed ha ha1 Zp]
  congr 1
  unfold angleVel
  field_simp [(den_pos ha φ).ne',Zp.ne'] <;>ring

theorem actual_sphere_EL (B : OrthoPair) {a Z : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z) (L φ : ℝ) :
    ∃ V : D3Transverse, HasDerivAt (sphereMomentum B L a Z) V φ ∧
      ∀ u, sphereTangent (greatCircle B 1 (anglePos a φ)) u → inner ℝ V u = 0 := by
  change ∃ V : D3Transverse,
    HasDerivAt (fun t ↦ sphereMomentum B L a Z t) V φ ∧
      ∀ u, sphereTangent (greatCircle B 1 (anglePos a φ)) u → inner ℝ V u = 0
  simp_rw [sphereMomentum_exact B ha ha1 Zp]
  have H := (greatCircle_second B 1 (anglePos a φ)).scomp φ (actual_angle_pos ha φ)
  let c := L^2*sqrt (1-a)/Z
  refine ⟨c • (angleVel a φ • circleA B 1 (anglePos a φ)),H.const_smul c,?_⟩
  intro u hu
  simp only [circleA,real_inner_smul_left]
  change inner ℝ (greatCircle B 1 (anglePos a φ)).val u=0 at hu
  rw [hu]
  ring

#print axioms actual_x_EL
#print axioms actual_theta_EL
#print axioms actual_radial_EL
#print axioms actual_sphere_EL
end AdS5CFT4.Moduli.InternalWilson
