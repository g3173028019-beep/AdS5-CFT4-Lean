import AdS5CFT4.Gauge.KKThermalTrace
/-! Actual physical primary minus gauge-null subtractions
have nonnegative ordinary Boltzmann weights. This verifies
that the split trace is not merely a formal grading trick. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKThermal
open Real AdS5CFT4.Moduli.KKWeyl
open AdS5CFT4.Gauge.RP5KK (desc)
theorem mult_nonnegative {p:ℕ}{r:Row}(hr:r∈rowsAt p):0≤(AdS5CFT4.Moduli.KKWeyl.multiplicity p r:ℚ):=by
  have E:=admissible hr
  have H:0≤(p:ℚ)-r.bShift:=sub_nonneg.mpr (by exact_mod_cast E.1)
  unfold AdS5CFT4.Moduli.KKWeyl.multiplicity su4Dimension
  positivity
theorem unsigned_pos {p:ℕ}{r:Row}(hr:r∈rowsAt p)(d e:ℕ):0≤unsignedWeight p r d e:=by
  have M:=mult_nonnegative hr
  unfold unsignedWeight
  exact_mod_cast (show 0≤AdS5CFT4.Moduli.KKWeyl.multiplicity p r*(d:ℚ)*e by positivity)
theorem ghost_weight_le {p:ℕ}{r:Row}(hr:r∈rowsAt p):
    unsignedWeight p r (r.dL-1) (r.dR-1)≤unsignedWeight p r r.dL r.dR:=by
  have M:=mult_nonnegative hr
  have A:((r.dL-1:ℕ):ℚ)≤r.dL:=by exact_mod_cast Nat.sub_le r.dL 1
  have B:((r.dR-1:ℕ):ℚ)≤r.dR:=by exact_mod_cast Nat.sub_le r.dR 1
  unfold unsignedWeight
  exact_mod_cast (mul_le_mul (mul_le_mul_of_nonneg_left A M) B (by positivity) (by positivity))
theorem actual_row_nonneg {p:ℕ}{r:Row}(hr:r∈rowsAt p){y:ℝ}(hy:0≤y)(hy1:y≤1):
    0≤unsignedRow p y r:=by
  have G:=unsigned_pos hr r.dL r.dR
  unfold unsignedRow
  split_ifs
  · have A:=ghost_weight_le hr
    have B:y^(r.shiftHalf+2)≤y^r.shiftHalf:=pow_le_pow_of_le_one hy hy1 (by omega)
    exact sub_nonneg.mpr (mul_le_mul A B (pow_nonneg hy _) G)
  · exact sub_nonneg.mpr (by positivity)
theorem chars_nonnegative(p:ℕ){y:ℝ}(hy:0≤y)(hy1:y≤1):
    0≤bosonChar p y ∧ 0≤fermionChar p y:=by
  constructor
  · unfold bosonChar
    apply List.sum_nonneg
    intro a ha
    rcases List.mem_map.mp ha with ⟨r,hr,h⟩
    subst a
    unfold bosonRow
    split_ifs
    · exact actual_row_nonneg hr hy hy1
    · rfl
  · unfold fermionChar
    apply List.sum_nonneg
    intro a ha
    rcases List.mem_map.mp ha with ⟨r,hr,h⟩
    subst a
    unfold fermionRow
    split_ifs
    · rfl
    · exact actual_row_nonneg hr hy hy1
theorem actual_positive_weights(even:Bool){y:ℝ}(hy:0≤y)(hy1:y≤1)(q:ℕ×ℕ):
    0≤bosonPair even y q ∧ 0≤fermionPair even y q:=by
  have E:=chars_nonnegative (level even q.1) hy hy1
  constructor
  · unfold bosonPair
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hy _) E.1) (by unfold desc;positivity)) (pow_nonneg (sq_nonneg _) _)
  · unfold fermionPair
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hy _) E.2) (by unfold desc;positivity)) (pow_nonneg (sq_nonneg _) _)
#print axioms actual_row_nonneg
#print axioms actual_positive_weights
end AdS5CFT4.Gauge.KKThermal
