import AdS5CFT4.SUSY.MarginalTimeMomentParts

/-! Actual obstruction to using an undirected positive-
time marginal susceptibility integral for an excited
state. A single nonzero lower-energy transition
already forces positive-time connected absolute
divergence for one Hermitian source. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalTimeMoment
open Real Complex Set MeasureTheory
open scoped ComplexConjugate
variable {I:Type*}[Countable I]

def positiveCell(d:Data I)(i:I)(t:ℝ):ℝ:=Complex.normSq (d.x i)*Real.exp (-(d.gap i*t))

lemma positiveCell_nonneg(d:Data I)(i:I)(t:ℝ):0≤positiveCell d i t:=
  mul_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le

lemma actual_same_source_cell(d:Data I)(Y:d.y=d.x)(i:I)(t:ℝ):
    rawCell d i t=(positiveCell d i t:ℂ):=by
  unfold rawCell cross positiveCell
  rw [Y,mul_comm (conj (d.x i)),Complex.mul_conj]
  push_cast
  rfl

lemma actual_same_source_read(d:Data I)(Y:d.y=d.x)(t:ℝ):
    rawCorrelator d t=(∑'i,positiveCell d i t:ℝ):=by
  unfold rawCorrelator
  rw [Complex.ofReal_tsum]
  exact tsum_congr (fun i=>actual_same_source_cell d Y i t)

lemma same_source_summable(d:Data I)(Y:d.y=d.x){A t:ℝ}
    (B:∀i,-A≤d.gap i)(T:0≤t):Summable (fun i=>positiveCell d i t):=by
  have H:=actual_raw_absolute d B T
  simp_rw [actual_same_source_cell d Y,Complex.norm_real,
    Real.norm_of_nonneg (positiveCell_nonneg d _ _)] at H
  exact H

theorem actual_lower_growth(d:Data I)(Y:d.y=d.x){A t:ℝ}(B:∀i,-A≤d.gap i)
    (T:0≤t)(j:I)(L:d.gap j<0):
    Complex.normSq (d.x j)≤‖rawCorrelator d t‖:=by
  have N:0≤∑'i,positiveCell d i t:=tsum_nonneg (fun i=>positiveCell_nonneg d i t)
  rw [actual_same_source_read d Y,Complex.norm_real,Real.norm_of_nonneg N]
  calc
    _≤positiveCell d j t:=by
      unfold positiveCell
      apply le_mul_of_one_le_right (Complex.normSq_nonneg _)
      exact Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg L.le T))
    _≤_ := (same_source_summable d Y B T).le_tsum j (fun i _=>positiveCell_nonneg d i t)

theorem actual_excited_undirected_divergence(d:Data I)(Y:d.y=d.x)
    {A:ℝ}(B:∀i,-A≤d.gap i)(j:I)(L:d.gap j<0)(J:d.x j≠0):
    ¬IntegrableOn (rawCorrelator d) (Ioi (0:ℝ)):=by
  intro H
  have K:Integrable (fun _:ℝ=>Complex.normSq (d.x j)) (volume.restrict (Ioi (0:ℝ))):=by
    apply H.norm.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    exact actual_lower_growth d Y B T.le j L
  have C:Complex.normSq (d.x j)≠0:=by simpa using J
  have M: IsFiniteMeasure (volume.restrict (Ioi (0:ℝ))):=
    (integrable_const_iff_isFiniteMeasure C).mp K
  have F:=M.measure_univ_lt_top
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioi] at F
  exact (lt_irrefl _ F)

#print axioms actual_lower_growth
#print axioms actual_excited_undirected_divergence
end AdS5CFT4.SUSY.MarginalTimeMoment
