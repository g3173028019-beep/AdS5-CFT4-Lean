import AdS5CFT4.SUSY.PositiveCrossingAllCentral

/-! Uniform reference-point majorant across the actual
interacting central-charge range, using the same verified
BRR short source. The endpoint q values bound the affine
expression, not extend its physical domain. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Finset

lemma source2_affine(q:ℝ):S2q q=(1-3*q/4)*S2q 0+(3*q/4)*S2q (4/3):=by
  unfold S2q
  simp_rw [short_at_third,short_at_twothirds]
  ring

private lemma square_bounds {x l h:ℝ}(L:l≤x)(H:x≤h)(N:h≤0):h^2≤x^2 ∧ x^2≤l^2:=by
  constructor
  · have E:=mul_nonneg (sub_nonneg.mpr H) (show -(h+x)≥0 by linarith)
    nlinarith
  · have E:=mul_nonneg (sub_nonneg.mpr L) (show -(x+l)≥0 by linarith)
    nlinarith

lemma source2_end0:S2q 0<1/10:=by
  have A:=log_two_thirds_precise
  have B:=log_one_third_precise
  have A2:=square_bounds A.1 A.2 (by norm_num)
  have B2:=square_bounds B.1 B.2 (by norm_num)
  unfold S2q
  rw [short_at_third,short_at_twothirds]
  norm_num at A B A2 B2 ⊢
  linarith [A.1,A.2,A2.1,A2.2,B.1,B.2,B2.1,B2.2]

lemma source2_end4:S2q (4/3)<1/10:=by
  have A:=log_two_thirds_precise
  have B:=log_one_third_precise
  have A2:=square_bounds A.1 A.2 (by norm_num)
  have B2:=square_bounds B.1 B.2 (by norm_num)
  unfold S2q
  rw [short_at_third,short_at_twothirds]
  norm_num at A B A2 B2 ⊢
  linarith [A.1,A.2,A2.1,A2.2,B.1,B.2,B2.1,B2.2]

theorem uniform_source2 {c:ℝ}(hc:3/4<c):S2 c<1/10:=by
  rw [(actual_sources_q c).2,source2_affine]
  have P:0<c:=by linarith
  have L:0<3*c⁻¹/4:=by positivity
  have U:c⁻¹≤4/3:=by rw [←one_div];apply (div_le_iff₀ P).2;linarith
  have A:=mul_le_mul_of_nonneg_left source2_end0.le (show 0≤1-3*c⁻¹/4 by linarith)
  have B:=mul_lt_mul_of_pos_left source2_end4 L
  linarith

theorem uniform_high_bound {ι:Type*}(d:ι→Datum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c)):
    Summable (fun j=>weight (d j)*(d j).gHigh) ∧
    (∑' j,weight (d j)*(d j).gHigh)<8:=by
  obtain ⟨_,P,Q⟩:=positive_total_bound d c (shortDiag c⁻¹ (1/3)) (shortDiag c⁻¹ (2/3)) cross
  change (∑' j,weight (d j)*(d j).gHigh)≤80*S2 c at Q
  exact ⟨P,by linarith [uniform_source2 hc]⟩

#print axioms uniform_source2
#print axioms uniform_high_bound
end AdS5CFT4.SUSY.PositiveCrossing
