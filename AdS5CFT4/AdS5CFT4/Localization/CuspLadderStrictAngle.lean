import AdS5CFT4.Localization.CuspLadderAngleContinuity
/-! A strict finite-angle spectral response from the original form.
The exact resolvent difference and its quadratic supporting line give
a strict decrease of the Rayleigh infimum, without assuming a compact
minimizing sequence or an arbitrary-angle bound eigenfunction. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

lemma angle_tangent{φ ψ:ℝ}(P:-1 < cos φ)(Q:-1 < cos ψ)(C:cos ψ ≤ cos φ)(r x:ℝ):
    (1+16*(cos φ-cos ψ)*r)*shape φ x-8*(cos φ-cos ψ)*r^2 ≤ shape ψ x:=by
  let d:=cos φ-cos ψ
  have D:0 ≤ d:=sub_nonneg.mpr C
  have A:=mul_le_mul_of_nonneg_left (shape_cos_order P Q C x) (shape_bound P x).1
  have B:=mul_le_mul_of_nonneg_left A (show 0 ≤ 8*d by positivity)
  have S:=mul_nonneg (show 0 ≤ 8*d by positivity) (sq_nonneg (shape φ x-r))
  have H:=shape_difference P Q x
  change shape ψ x-shape φ x=8*d*(shape φ x*shape ψ x) at H
  change (1+16*d*r)*shape φ x-8*d*r^2 ≤ shape ψ x
  linarith only [B,S,H]

lemma potential_tangent{φ ψ:ℝ}(P:-1 < cos φ)(Q:-1 < cos ψ)(C:cos ψ ≤ cos φ)(r:ℝ)(F:Trial):
    (1+16*(cos φ-cos ψ)*r)*potential φ F-8*(cos φ-cos ψ)*r^2 ≤ potential ψ F:=by
  let a:=1+16*(cos φ-cos ψ)*r
  let b:=8*(cos φ-cos ψ)*r^2
  have I:Integrable (fun x=>a*(shape φ x*F.f x^2)-b*F.f x^2):=
    ((actual_potential_L1 P F).const_mul a).sub (F.norm_L1.const_mul b)
  have H:=integral_mono I (actual_potential_L1 Q F) (fun x=>by
    change a*(shape φ x*F.f x^2)-b*F.f x^2 ≤ shape ψ x*F.f x^2
    have E:=mul_le_mul_of_nonneg_right (angle_tangent P Q C r x) (sq_nonneg (F.f x))
    change (a*shape φ x-b)*F.f x^2 ≤ _ at E
    linarith only [E])
  rw [integral_sub ((actual_potential_L1 P F).const_mul a) (F.norm_L1.const_mul b),integral_const_mul,integral_const_mul] at H
  change a*potential φ F-b ≤ potential ψ F
  unfold potential
  apply (le_div_iff₀ F.norm_pos).2
  have T:trialNorm F≠0:=F.norm_pos.ne'
  change (a*((∫x,shape φ x*F.f x^2)/trialNorm F)-b)*trialNorm F ≤ _
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ T]
  exact H

theorem actual_angle_quantitative{κ φ ψ:ℝ}(K:0 < κ)(P:-1 < cos φ)(Q:-1 < cos ψ)(C:cos ψ ≤ cos φ):
    groundEnergy κ ψ ≤ groundEnergy κ φ-8*(cos φ-cos ψ)*(groundEnergy κ φ)^2/κ:=by
  let d:=cos φ-cos ψ
  let E:=groundEnergy κ φ
  let r:=-E/κ
  have D:0 ≤ d:=sub_nonneg.mpr C
  have N:E < 0:=actual_ground_negative K P
  have R:0 < r:=div_pos (neg_pos.mpr N) K
  let a:=1+16*d*r
  have A:0 < a:=by dsimp [a];positivity
  have H:groundEnergy κ ψ ≤ a*E+κ*(8*d*r^2):=by
    apply ground_affine K K Q P A
    intro F
    have L:=potential_tangent P Q C r F
    change a*potential φ F-8*d*r^2 ≤ potential ψ F at L
    have J:=mul_le_mul_of_nonneg_left L K.le
    have B:=mul_nonneg (show 0 ≤ 16*d*r by positivity) (kinetic_nonneg F)
    unfold rayleigh
    dsimp only [a] at *
    linarith only [J,B]
  have J:a*E+κ*(8*d*r^2)=E-8*d*E^2/κ:=by
    dsimp only [a,r]
    field_simp [K.ne']
    ring
  rw [J] at H
  exact H

theorem actual_strict_angle{κ φ ψ:ℝ}(K:0 < κ)(P:-1 < cos φ)(Q:-1 < cos ψ)(C:cos ψ < cos φ):
    groundEnergy κ ψ < groundEnergy κ φ:=by
  have E:=actual_ground_negative K P
  have D:0 < cos φ-cos ψ:=sub_pos.mpr C
  have T:0 < 8*(cos φ-cos ψ)*(groundEnergy κ φ)^2/κ:=
    div_pos (mul_pos (mul_pos (by norm_num) D) (sq_pos_of_ne_zero E.ne)) K
  have H:=actual_angle_quantitative K P Q C.le
  linarith only [H,T]

#print axioms actual_angle_quantitative
#print axioms actual_strict_angle
end AdS5CFT4.Localization.LadderFinite
