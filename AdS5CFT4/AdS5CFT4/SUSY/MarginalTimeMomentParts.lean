import AdS5CFT4.SUSY.MarginalTimeMomentMeasure

/-! Directional spectral projection of the actual
Euclidean external-state insertion correlator. Upper
energy transitions decay for positive Euclidean time;
lower energy transitions decay for negative Euclidean
time. In particular an excited state's full positive
time correlator cannot indiscriminately be integrated. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalTimeMoment
open Real Set MeasureTheory
open scoped ComplexConjugate
variable {I:Type*}[Countable I]

def filterData(d:Data I)(P:I→Prop)[DecidablePred P]:Data I where
  gap:=d.gap
  δ:=d.δ
  positive:=d.positive
  isolated:=d.isolated
  x:=fun i=>if P i then d.x i else 0
  y:=d.y
  x_ref:=d.x_ref.of_nonneg_of_le
    (fun _=>sq_nonneg _) (fun i=>by split <;>simp [sq_nonneg])
  y_ref:=d.y_ref

lemma filtered_cross(d:Data I)(P:I→Prop)[DecidablePred P](i:I):
    cross (filterData d P) i=if P i then cross d i else 0:=by
  unfold cross filterData
  by_cases H:P i <;>simp [H]

def rawCell(d:Data I)(i:I)(t:ℝ):ℂ:=cross d i*(Real.exp (-(d.gap i*t)):ℂ)

def rawCorrelator(d:Data I)(t:ℝ):ℂ:=∑'i,rawCell d i t

def rawPart(d:Data I)(P:I→Prop)[DecidablePred P](t:ℝ):ℂ:=rawCorrelator (filterData d P) t

def above(d:Data I)(i:I):Prop:=0<d.gap i
def below(d:Data I)(i:I):Prop:=d.gap i<0

instance aboveDecidable(d:Data I):DecidablePred (above d):=fun _=>Classical.propDecidable _
instance belowDecidable(d:Data I):DecidablePred (below d):=fun _=>Classical.propDecidable _

def upper(d:Data I):Data I:=filterData d (above d)
def lower(d:Data I):Data I:=filterData d (below d)

lemma gap_nonzero(d:Data I)(i:I):d.gap i≠0:=abs_pos.mp (gap_positive d i)

lemma actual_raw_absolute(d:Data I){A t:ℝ}(B:∀i,-A≤d.gap i)(T:0≤t):
    Summable (fun i=>‖rawCell d i t‖):=by
  apply ((cross_summable d).mul_right (Real.exp (A*t))).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro i
  rw [rawCell,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (B i) T])

theorem actual_upper_time(d:Data I)(t:ℝ):
    rawPart d (above d) t=stableCorrelator (upper d) t:=by
  unfold rawPart rawCorrelator stableCorrelator upper
  apply tsum_congr
  intro i
  unfold rawCell crossMoment decayMoment
  rw [filtered_cross]
  by_cases H:above d i
  · simp [H,filterData,abs_of_pos (show 0<d.gap i from H)]
  · simp [H]

theorem actual_lower_reverse_time(d:Data I)(t:ℝ):
    rawPart d (below d) (-t)=stableCorrelator (lower d) t:=by
  unfold rawPart rawCorrelator stableCorrelator lower
  apply tsum_congr
  intro i
  unfold rawCell crossMoment decayMoment
  rw [filtered_cross]
  by_cases H:below d i
  · simp [H,filterData,abs_of_neg (show d.gap i<0 from H)]
  · simp [H]

theorem actual_raw_partition(d:Data I){A t:ℝ}(B:∀i,-A≤d.gap i)(T:0≤t):
    rawCorrelator d t=rawPart d (above d) t+rawPart d (below d) t:=by
  change (∑'i,rawCell d i t)=(∑'i,rawCell (upper d) i t)+(∑'i,rawCell (lower d) i t)
  rw [←(actual_raw_absolute (upper d) B T).of_norm.tsum_add
    (actual_raw_absolute (lower d) B T).of_norm]
  apply tsum_congr
  intro i
  unfold rawCell
  unfold upper lower
  rw [filtered_cross,filtered_cross]
  by_cases H:above d i
  · have J:¬below d i:=by unfold above at H;unfold below;linarith
    simp [H,J,filterData]
  · have J:below d i:=lt_of_le_of_ne (le_of_not_gt H) (gap_nonzero d i)
    simp [H,J,filterData]

#print axioms actual_raw_absolute
#print axioms actual_upper_time
#print axioms actual_lower_reverse_time
#print axioms actual_raw_partition
end AdS5CFT4.SUSY.MarginalTimeMoment
