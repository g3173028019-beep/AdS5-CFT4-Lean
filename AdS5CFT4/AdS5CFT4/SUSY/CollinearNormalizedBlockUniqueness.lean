import AdS5CFT4.SUSY.CollinearSingleBlockInverse
/-! Same true shifted dimension and spin means the same independently
specified DO wave, up to its actual positive normalization. The
positive primary head coefficient prevents a zero normalization.
Comparing the literal scaled blocks by the measured spectral inverse
therefore fixes every relative descendant coefficient. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter PositiveLightcone PositiveCrossing CrossedDO
open scoped Topology Classical

lemma actual_positive_primary_head(d:PrimaryDatum)(S:InteriorSummable (primaryMode d))
    (A:0<d.amplitude)(B:0<d.B 0 d.spin)(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):
    0<primaryBlock d x y:=by
  have P:0<(primaryMode d (0,d.spin,0)).weight:=by
    unfold primaryMode
    simp only [zero_le,ite_true]
    exact div_pos (mul_pos A B) (by positivity)
  have C:0<lcCell (primaryMode d) x y (0,d.spin,0):=
    mul_pos (mul_pos P (rpow_pos_of_pos (radial_pos X.1 X.2) _)) (rpow_pos_of_pos (radial_pos Y.1 Y.2) _)
  exact C.trans_le ((S x X y Y).le_tsum _ (fun p _=>lcCell_nonneg _ (primary_mode_nonneg d) x y X Y p))

theorem actual_normalized_desc_consistency(d e:PrimaryDatum)
    (W:(d.spin:ℝ)+6<d.dim)(V:(e.spin:ℝ)+6<e.dim)(R:DOBlockRead d)(T:DOBlockRead e)
    (S:InteriorSummable (primaryMode d))(U:InteriorSummable (primaryMode e))
    (A:0<d.amplitude)(B:0<e.amplitude)(C:0<d.B 0 d.spin)(D:0<e.B 0 e.spin)
    (E:d.dim=e.dim)(J:d.spin=e.spin):
    ∀n j,d.B n j/d.B 0 d.spin=e.B n j/e.B 0 e.spin:=by
  obtain ⟨c,c0,F⟩:=actual_primary_low_wave_read d W R
  obtain ⟨v,v0,G⟩:=actual_primary_low_wave_read e V T
  have X:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have Y:(3/4:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have CP:0<c:=by
    by_contra! N
    have P:=actual_positive_primary_head d S A C (1/2) (3/4) X Y
    rw [F _ X _ Y (by norm_num),le_antisymm N c0,zero_mul] at P
    exact lt_irrefl _ P
  have VP:0<v:=by
    by_contra! N
    have P:=actual_positive_primary_head e U B D (1/2) (3/4) X Y
    rw [G _ X _ Y (by norm_num),le_antisymm N v0,zero_mul] at P
    exact lt_irrefl _ P
  have M:∀x∈UnitOpen,∀y∈UnitOpen,x<y→primaryBlock (scalePrimary d v v0) x y=primaryBlock (scalePrimary e c c0) x y:=by
    intro x X y Y P
    rw [actual_scale_primary_block,actual_scale_primary_block,F x X y Y P.ne,G x X y Y P.ne]
    have L:lcLowHalf d=lcLowHalf e:=by unfold lcLowHalf;rw [E,J]
    rw [L,J]
    ring
  have K:=actual_single_block_coefficients (scalePrimary d v v0) (scalePrimary e c c0) E
    (actual_scale_primary_summable d v v0 S) (actual_scale_primary_summable e c c0 U) M
  intro n j
  have Hn:=K n j
  have H0:=K 0 d.spin
  change (v*d.amplitude)*d.B n j=(c*e.amplitude)*e.B n j at Hn
  change (v*d.amplitude)*d.B 0 d.spin=(c*e.amplitude)*e.B 0 d.spin at H0
  rw [J] at H0
  apply (div_eq_div_iff C.ne' D.ne').2
  apply mul_left_cancel₀ (mul_ne_zero VP.ne' A.ne')
  have H1:(v*d.amplitude)*(d.B n j*e.B 0 e.spin)=(v*d.amplitude)*(d.B 0 e.spin*e.B n j):=by
    linear_combination e.B 0 e.spin*Hn-e.B n j*H0
  simpa [J,mul_comm (e.B n j)] using H1

#print axioms actual_normalized_desc_consistency
end AdS5CFT4.SUSY.CollinearVisible
