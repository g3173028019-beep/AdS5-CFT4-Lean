import AdS5CFT4.Localization.CuspLadderBirmanGroundLine
import AdS5CFT4.Localization.CuspLadderHarmonicBounds
/-! Selected nonprotected finite-coupling dynamics:
the actual generic-angle ground cannot stay on the same
ray at two distinct effective couplings. Thus the true
ground energy is strictly concave (not just decreasing)
and real measured potential/kinetic expectations increase
strictly. This uses actual differential equations and full
admissible ground-line uniqueness. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderBirman
open Perturbative.CuspLadder

lemma shape_nonconstant{φ:ℝ}(P:-1<Real.cos φ):shape φ 1<shape φ 0:=by
  open LadderHarmonic in
  have H:=dip_rational_lower P 1
  have Z:0<z φ 1:=by unfold z u;positivity [width_pos P]
  rw [shape_zero]
  unfold dip at H
  linarith [mul_pos (peak_pos P) Z]

lemma proportional_states_eq_coupling{κ₁ κ₂ φ a₁ a₂:ℝ}(P:-1<Real.cos φ)
    (S:PositiveState κ₁ φ a₁)(T:PositiveState κ₂ φ a₂)(c:ℝ)
    (J:∀x,S.trial.f x=c*T.trial.f x):κ₁=κ₂:=by
  have F:S.trial.f=fun x=>c*T.trial.f x:=funext J
  have V(x:ℝ):S.trial.v x=c*T.trial.v x:=by
    have A:=S.trial.jet x
    rw [F] at A
    exact A.unique ((T.trial.jet x).const_mul c)
  have G:S.trial.v=fun x=>c*T.trial.v x:=funext V
  have B(x:ℝ):((a₁^2-κ₁*shape φ x)*S.trial.f x)=c*((a₂^2-κ₂*shape φ x)*T.trial.f x):=by
    have A:=S.second x
    rw [G] at A
    exact A.unique ((T.second x).const_mul c)
  have E(x:ℝ):(a₁^2-κ₁*shape φ x)=(a₂^2-κ₂*shape φ x):=by
    have H:=B x
    rw [mul_left_comm c,←J x] at H
    exact mul_right_cancel₀ (S.positive x).ne' H
  have Q:(κ₁-κ₂)*(shape φ 0-shape φ 1)=0:=by linear_combination -(E 0)+(E 1)
  exact sub_eq_zero.mp ((mul_eq_zero.mp Q).resolve_right (sub_ne_zero.mpr (shape_nonconstant P).ne'))

theorem no_common_ground{κ₁ κ₂ φ a₁ a₂:ℝ}(K₂:0<κ₂)(P:-1<Real.cos φ)
    (A₂:0<a₂)(D:κ₁≠κ₂)(S:PositiveState κ₁ φ a₁)(T:PositiveState κ₂ φ a₂):
    rayleigh κ₂ φ S.trial≠ -a₂^2:=by
  intro E
  have J:=actual_ground_line K₂ P A₂ T S.trial E
  exact D (proportional_states_eq_coupling P S T _ J)

theorem strict_measured_coupling{κ₁ κ₂ φ a₁ a₂:ℝ}(K:0<κ₁)(D:κ₁<κ₂)(P:-1<Real.cos φ)
    (A:0<a₁)(B:0<a₂)(S:PositiveState κ₁ φ a₁)(T:PositiveState κ₂ φ a₂)
    (H:groundEnergy κ₁ φ= -a₁^2)(J:groundEnergy κ₂ φ= -a₂^2):
    potential φ S.trial < -(groundEnergy κ₂ φ-groundEnergy κ₁ φ)/(κ₂-κ₁) ∧
    -(groundEnergy κ₂ φ-groundEnergy κ₁ φ)/(κ₂-κ₁)<potential φ T.trial ∧
    kinetic S.trial<kinetic T.trial:=by
  have K₂:=K.trans D
  have E1:=actual_state_energy K P A S
  have E2:=actual_state_energy K₂ P B T
  have H1:groundEnergy κ₂ φ<rayleigh κ₂ φ S.trial:=by
    have W:=ground_upper K₂.le P S.trial
    exact lt_of_le_of_ne W (by rw [J];exact (no_common_ground K₂ P B D.ne S T).symm)
  have H2:groundEnergy κ₁ φ<rayleigh κ₁ φ T.trial:=by
    have W:=ground_upper K.le P T.trial
    exact lt_of_le_of_ne W (by rw [H];exact (no_common_ground K P A D.ne' T S).symm)
  have R1:rayleigh κ₂ φ S.trial=groundEnergy κ₁ φ-(κ₂-κ₁)*potential φ S.trial:=by rw [H,←E1];unfold rayleigh;ring
  have R2:rayleigh κ₁ φ T.trial=groundEnergy κ₂ φ+(κ₂-κ₁)*potential φ T.trial:=by rw [J,←E2];unfold rayleigh;ring
  rw [R1] at H1
  rw [R2] at H2
  have U:potential φ S.trial< -(groundEnergy κ₂ φ-groundEnergy κ₁ φ)/(κ₂-κ₁):=
    (lt_div_iff₀ (sub_pos.mpr D)).mpr (by linarith)
  have V: -(groundEnergy κ₂ φ-groundEnergy κ₁ φ)/(κ₂-κ₁)<potential φ T.trial:=
    (div_lt_iff₀ (sub_pos.mpr D)).mpr (by linarith)
  have W:=U.trans V
  have L:0<κ₁*(potential φ T.trial-potential φ S.trial):=mul_pos K (sub_pos.mpr W)
  have M:kinetic S.trial<kinetic T.trial:=by
    unfold rayleigh at E1 E2
    rw [H,J] at H2
    nlinarith only [H2,E1,E2,L]
  exact ⟨U,V,M⟩

theorem actual_strict_concavity{κ₁ κ₂ φ t:ℝ}(K:0<κ₁)(D:κ₁<κ₂)(P:0<φ)(Q:φ<π)
    (A:0<t)(B:t<1):
    t*groundEnergy κ₁ φ+(1-t)*groundEnergy κ₂ φ<groundEnergy (t*κ₁+(1-t)*κ₂) φ:=by
  let k:=t*κ₁+(1-t)*κ₂
  have U:0<k:=by unfold k;positivity [K.trans D,sub_pos.mpr B]
  have W:κ₁<k:=by unfold k;nlinarith [mul_pos (sub_pos.mpr B) (sub_pos.mpr D)]
  have K₂:=K.trans D
  have C:=physical_cos P Q
  rcases generic_angle_ground U P Q with ⟨a,X,Y,N,S,E,F⟩
  rcases generic_angle_ground K P Q with ⟨a₁,X₁,Y₁,N₁,S₁,E₁,F₁⟩
  have H1:groundEnergy κ₁ φ<rayleigh κ₁ φ S.trial:=by
    apply lt_of_le_of_ne (ground_upper K.le C S.trial)
    rw [E₁]
    exact (no_common_ground K C X₁ W.ne' S S₁).symm
  have H2:groundEnergy κ₂ φ≤rayleigh κ₂ φ S.trial:=ground_upper K₂.le C S.trial
  have T:=add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left H1 A) (mul_le_mul_of_nonneg_left H2 (sub_nonneg.mpr B.le))
  have R:t*rayleigh κ₁ φ S.trial+(1-t)*rayleigh κ₂ φ S.trial=rayleigh k φ S.trial:=by unfold rayleigh k;ring
  rw [R,F] at T
  exact T

#print axioms no_common_ground
#print axioms strict_measured_coupling
#print axioms actual_strict_concavity
end AdS5CFT4.Localization.LadderBirman
