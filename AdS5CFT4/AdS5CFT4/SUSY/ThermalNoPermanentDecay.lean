import AdS5CFT4.SUSY.ThermalRecurrenceLimit

/-! No permanent nontrivial late-time decay of the
actual regulated discrete thermal correlator. Any
nonzero-frequency nonzero transition makes the
initial midpoint weight strictly greater than the
positive Cesàro plateau. Uniform recurrence excludes
an ordinary limit in this case. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set MeasureTheory
open scoped Topology Interval

lemma actual_mid_initial(d:Data):midCorrelator d 0=(∑'p,midWeight d p:ℝ):=by
  unfold midCorrelator
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro p
  simp [midCell,oscillation]

def nonzeroTransition(d:Data)(p:Pair):ℝ:=if gap d p=0 then 0 else midWeight d p

lemma nonzeroTransition_nonneg(d:Data)(p:Pair):0≤nonzeroTransition d p:=by
  unfold nonzeroTransition
  split <;>simp [midWeight_nonneg]

lemma nonzeroTransition_summable(d:Data):Summable (nonzeroTransition d):=
  (actual_midWeight_summable d).of_nonneg_of_le (nonzeroTransition_nonneg d)
    (fun p=>by unfold nonzeroTransition;split <;>simp [midWeight_nonneg])

lemma actual_initial_plateau_gap(d:Data):
    midCorrelator d 0-plateau d=(∑'p,nonzeroTransition d p:ℝ):=by
  rw [actual_mid_initial]
  unfold plateau
  have H:Summable (fun p=>if gap d p=0 then midWeight d p else 0):=
    (actual_midWeight_summable d).of_nonneg_of_le
      (fun p=>by split <;>simp [midWeight_nonneg]) (fun p=>by split <;>simp [midWeight_nonneg])
  have J:∑'p,plateauWeight d p=((∑'p:Pair,if gap d p=0 then midWeight d p else 0):ℝ):=by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro p
    unfold plateauWeight
    split <;>simp
  rw [J,←Complex.ofReal_sub,←(actual_midWeight_summable d).tsum_sub H]
  congr 1
  apply tsum_congr
  intro p
  unfold nonzeroTransition
  split <;>simp

theorem actual_initial_strict_plateau(d:Data)(p:Pair)
    (N:gap d p≠0)(P:0<midWeight d p):
    (plateau d).re<(midCorrelator d 0).re:=by
  have H:=congrArg Complex.re (actual_initial_plateau_gap d)
  simp only [Complex.sub_re,Complex.ofReal_re] at H
  have J:nonzeroTransition d p≤∑'q,nonzeroTransition d q:=
    (nonzeroTransition_summable d).le_tsum p (fun q _=>nonzeroTransition_nonneg d q)
  simp [nonzeroTransition,N] at J
  change midWeight d p≤∑'q,nonzeroTransition d q at J
  linarith

lemma constant_thermal_average(d:Data)(c:ℂ)(H:∀t,midCorrelator d t=c):
    Tendsto (timeAverage d) atTop (𝓝 c):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T TP
  unfold timeAverage
  simp_rw [H]
  rw [intervalIntegral.integral_const]
  simp [Algebra.smul_def,TP.ne',←mul_assoc]

theorem actual_no_thermal_limit(d:Data)(p:Pair)(N:gap d p≠0)(P:0<midWeight d p):
    ¬∃c:ℂ,Tendsto (midCorrelator d) atTop (𝓝 c):=by
  rintro ⟨c,H⟩
  have J:=actual_mid_limit_constant d c H
  have K:=tendsto_nhds_unique (constant_thermal_average d c J) (actual_thermal_plateau d)
  have L:=actual_initial_strict_plateau d p N P
  rw [J 0,K] at L
  exact (lt_irrefl _ L)

theorem actual_no_connected_decay(d:Data)(p:Pair)(N:gap d p≠0)(P:0<midWeight d p):
    ¬Tendsto (fun t=>midCorrelator d t-plateau d) atTop (𝓝 0):=by
  intro H
  have J:=H.add_const (plateau d)
  apply actual_no_thermal_limit d p N P
  exact ⟨plateau d,by simpa using J⟩

#print axioms actual_initial_plateau_gap
#print axioms actual_no_thermal_limit
#print axioms actual_no_connected_decay
end AdS5CFT4.SUSY.ThermalLehmann
