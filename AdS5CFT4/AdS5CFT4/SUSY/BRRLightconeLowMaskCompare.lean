import AdS5CFT4.SUSY.BRRLightconePrimaryCompare
import AdS5CFT4.SUSY.LightconePrimaryMasks
/-! Infinite original low-twist primary subsets satisfy the same measured
spin-uniform comparison by genuine absolutely-convergent regrouping.
Higher descendants of those primaries are included in the estimate. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter MarginalSpin PositiveCrossing
open scoped Topology Classical

def lowCompareConstant:ℝ:=(9/2)*halfGauss
lemma lowCompareConstant_pos:0<lowCompareConstant:=by unfold lowCompareConstant;positivity [halfGauss_pos]

theorem actual_low_primary_mask_compare{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(keep:ι→Prop)
    (κ:ℝ)(K:∀i,keep i→((d i).dim-((d i).spin:ℝ))/2≤κ)(K4:κ≤4)
    (x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(B:x≤1/2)(T:3/4≤y):
    x^κ*lcSum (primaryMask d keep) (1/2) y≤lowCompareConstant*lcSum (allModes d) x y:=by
  have Xb:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  have A:=actual_primary_mask_sum d S keep (1/2) y Xb Y
  have E:=actual_primary_mask_sum d S keep x y X Y
  have P:x^κ*lcSum (primaryMask d keep) (1/2) y≤lowCompareConstant*lcSum (primaryMask d keep) x y:=by
    rw [A.2,E.2,←tsum_mul_left,←tsum_mul_left]
    apply (A.1.mul_left _).tsum_le_tsum _ (E.1.mul_left _)
    intro i
    by_cases U:keep i
    · simp only [U,if_pos]
      exact actual_BRR_low_primary_compare _ (W i) (R i) κ (K i U) K4 x y X Y B T
    · simp [U]
  exact P.trans (mul_le_mul_of_nonneg_left (actual_primary_mask_le_all d S keep x y X Y) lowCompareConstant_pos.le)

lemma actual_primary_mask_scaled_nonneg{ι:Type*}(d:ι→PrimaryDatum)(keep:ι→Prop)
    (x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen):0≤scaledTail (primaryMask d keep) 2 x y:=by
  unfold scaledTail lcSum
  exact mul_nonneg (rpow_nonneg (by linarith [Y.2]) _) (tsum_nonneg (lcCell_nonneg _ (primary_mask_positive _ _) x y X Y))

theorem actual_low_scaled_mask_compare{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(keep:ι→Prop)
    (κ:ℝ)(K:∀i,keep i→((d i).dim-((d i).spin:ℝ))/2≤κ)(K4:κ≤4)
    (x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(B:x≤1/2)(T:3/4≤y):
    x^κ*scaledTail (primaryMask d keep) 2 (1/2) y≤lowCompareConstant*((1-y)^2*lcSum (allModes d) x y):=by
  have A:=(actual_low_primary_mask_compare d S W R keep κ K K4 x y X Y B T)
  have J:=mul_le_mul_of_nonneg_left A (sq_nonneg (1-y))
  unfold scaledTail
  rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  linarith only [J]

#print axioms actual_low_primary_mask_compare
#print axioms actual_low_scaled_mask_compare
end AdS5CFT4.SUSY.PositiveLightcone
