import AdS5CFT4.Localization.CuspLadderCoupling
/-! Bounded perturbation argument for the actual non-polynomial ladder
kernel. On each compact regular-angle domain the spectral bottom is
Lipschitz in cos φ, independently of any eigenfunction existence. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

lemma shape_difference{φ ψ:ℝ}(P:-1 < cos φ)(Q:-1 < cos ψ)(x:ℝ):
    shape ψ x-shape φ x=8*(cos φ-cos ψ)*(shape φ x*shape ψ x):=by
  rw [shape_explicit,shape_explicit]
  have U:0 < cosh x+cos φ:=by linarith [one_le_cosh x]
  have V:0 < cosh x+cos ψ:=by linarith [one_le_cosh x]
  field_simp [U.ne',V.ne']
  <;>ring

lemma shape_angle_bound{φ ψ:ℝ}(P:-1 < cos φ)(Q:-1 < cos ψ)(x:ℝ):
    |shape ψ x-shape φ x| ≤ 8*|cos φ-cos ψ| *(peak φ*peak ψ):=by
  rw [shape_difference P Q,abs_mul,abs_mul,abs_of_pos (by norm_num : 0 < (8:ℝ)),
    abs_of_nonneg (mul_nonneg (shape_bound P x).1 (shape_bound Q x).1)]
  have L:=mul_le_mul (shape_bound P x).2 (shape_bound Q x).2
    (shape_bound Q x).1 (peak_pos P).le
  exact mul_le_mul_of_nonneg_left L (by positivity)

lemma potential_angle_bound{φ ψ:ℝ}(P:-1 < cos φ)(Q:-1 < cos ψ)(F:Trial):
    potential ψ F-potential φ F ≤ 8*|cos φ-cos ψ| *(peak φ*peak ψ):=by
  let c:=8*|cos φ-cos ψ| *(peak φ*peak ψ)
  have E:Integrable (fun x=>shape ψ x*F.f x^2-shape φ x*F.f x^2):=
    (actual_potential_L1 Q F).sub (actual_potential_L1 P F)
  have J:(∫x,shape ψ x*F.f x^2-shape φ x*F.f x^2) ≤ c*trialNorm F:=by
    rw [trialNorm,←integral_const_mul]
    apply integral_mono E (F.norm_L1.const_mul c)
    intro x
    have L:shape ψ x-shape φ x ≤ c:=(le_abs_self _).trans (shape_angle_bound P Q x)
    change shape ψ x*F.f x^2-shape φ x*F.f x^2 ≤ c*F.f x^2
    rw [←sub_mul]
    exact mul_le_mul_of_nonneg_right L (sq_nonneg _)
  rw [integral_sub (actual_potential_L1 Q F) (actual_potential_L1 P F)] at J
  unfold potential
  rw [←sub_div]
  exact (div_le_iff₀ F.norm_pos).2 J

theorem actual_angle_lipschitz{κ φ ψ:ℝ}(K:0 < κ)(P:-1 < cos φ)(Q:-1 < cos ψ):
    |groundEnergy κ φ-groundEnergy κ ψ| ≤ κ*(8*|cos φ-cos ψ| *(peak φ*peak ψ)):=by
  have E {a b:ℝ}(A:-1 < cos a)(B:-1 < cos b):
      groundEnergy κ a ≤ groundEnergy κ b+κ*(8*|cos a-cos b| *(peak a*peak b)):=by
    have L:groundEnergy κ a ≤ 1*groundEnergy κ b+κ*(8*|cos a-cos b| *(peak a*peak b)):=by
      apply ground_affine K K A B one_pos
      intro F
      have J:=mul_le_mul_of_nonneg_left (potential_angle_bound A B F) K.le
      unfold rayleigh
      linarith only [J]
    simpa only [one_mul] using L
  have L:=E P Q
  have R:=E Q P
  rw [abs_sub_comm (cos ψ) (cos φ),mul_comm (peak ψ) (peak φ)] at R
  exact abs_le.mpr ⟨by linarith only [R],by linarith only [L]⟩

#print axioms actual_angle_lipschitz
end AdS5CFT4.Localization.LadderFinite
