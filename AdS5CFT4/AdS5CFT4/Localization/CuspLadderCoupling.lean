import AdS5CFT4.Localization.CuspLadderAngleCompare
/-! Regular finite-coupling variational dynamics. The genuine Rayleigh
bottom varies continuously (bounded perturbation of its actual potential);
strict negative-energy scaling is not inferred from a formal eigenvalue. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

lemma ground_affine{κ κ' φ ψ:ℝ}(K:0  <  κ)(K':0  <  κ')
    (P:-1 < cos φ)(Q:-1 < cos ψ){a b:ℝ}(A:0  <  a)
    (H:∀ F:Trial,rayleigh κ φ F ≤ a*rayleigh κ' ψ F+b):
    groundEnergy κ φ ≤ a*groundEnergy κ' ψ+b:=by
  have E:(groundEnergy κ φ-b)/a ≤ groundEnergy κ' ψ:=by
    unfold groundEnergy
    have N:(Set.range (rayleigh κ' ψ)).Nonempty:=
      ⟨rayleigh κ' ψ (zeroTrial κ K),zeroTrial κ K,rfl⟩
    apply le_csInf N
    rintro _ ⟨F,rfl⟩
    apply (div_le_iff₀ A).2
    have L:=(ground_upper K.le P F).trans (H F)
    unfold groundEnergy at L
    linarith only [L]
  have J:=(div_le_iff₀ A).1 E
  linarith only [J]

lemma actual_ground_negative{κ φ:ℝ}(K:0  <  κ)(P:-1 < cos φ):groundEnergy κ φ < 0:=by
  have H:=(actual_finite_angle_bound K P).2
  have V:=nu_pos κ K
  apply lt_of_le_of_lt H
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos V)) (by norm_num)

theorem actual_strict_coupling{κ κ' φ:ℝ}(K:0  <  κ)(C:κ < κ')(P:-1 < cos φ):
    groundEnergy κ' φ < groundEnergy κ φ:=by
  have K':0  <  κ':=K.trans C
  have A:0 < κ'/κ:=div_pos K' K
  have B:1 < κ'/κ:=(lt_div_iff₀ K).2 (by simpa using C)
  have H:groundEnergy κ' φ ≤ (κ'/κ)*groundEnergy κ φ+0:=by
    apply ground_affine K' K P P A
    intro F
    unfold rayleigh
    have T:=mul_nonneg (sub_nonneg.mpr B.le) (kinetic_nonneg F)
    have Z:(κ'/κ)*κ=κ':=div_mul_cancel₀ _ K.ne'
    rw [mul_sub,←mul_assoc,Z]
    linarith only [T]
  have E:=actual_ground_negative K P
  have T:=mul_neg_of_pos_of_neg (sub_pos.mpr B) E
  nlinarith only [H,T]

theorem actual_coupling_lipschitz{κ κ' φ:ℝ}(K:0  <  κ)(K':0  <  κ')(P:-1 < cos φ):
    |groundEnergy κ φ-groundEnergy κ' φ| ≤ |κ-κ'| *peak φ:=by
  have H {u v:ℝ}(U:0  <  u)(V:0  <  v):
      groundEnergy u φ ≤ groundEnergy v φ+|u-v| *peak φ:=by
    have T:groundEnergy u φ ≤ 1*groundEnergy v φ+|u-v| *peak φ:=by
      apply ground_affine U V P P one_pos
      intro F
      have B:=mul_le_mul_of_nonneg_right (le_abs_self (v-u)) (potential_nonneg P F)
      rw [abs_sub_comm v u] at B
      have C:=mul_le_mul_of_nonneg_left (potential_upper P F) (abs_nonneg (u-v))
      unfold rayleigh
      linarith only [B,C]
    simpa using T
  have L:=H K K'
  have R:=H K' K
  rw [abs_sub_comm κ' κ] at R
  exact abs_le.mpr ⟨by linarith only [R],by linarith only [L]⟩

#print axioms actual_strict_coupling
#print axioms actual_coupling_lipschitz
end AdS5CFT4.Localization.LadderFinite
