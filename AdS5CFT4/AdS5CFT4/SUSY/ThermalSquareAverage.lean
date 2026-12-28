import AdS5CFT4.SUSY.ThermalWaveSquare
import Mathlib.Analysis.Normed.Group.Tannery

/-! Actual continuous-time mean square of the
connected midpoint thermal correlator. Product
Lehmann weights and differences of genuine gaps are
integrated and dominated before taking the late-time
limit. This gives a positive fluctuation floor, not
merely a qualitative recurrence result. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval
variable {I:Type*}[Countable I]

def avgWave(w ω:I→ℝ)(T:ℝ):ℂ:=T⁻¹ • ∫t in (0:ℝ)..T,waveSum w ω t

lemma actual_avgWave_sum(w ω:I→ℝ)(P:∀i,0≤w i)(S:Summable w){T:ℝ}(T0:0≤T):
    avgWave w ω T=∑'i,(w i:ℂ)*atomAverage (ω i) T:=by
  unfold avgWave
  have E:(∫t in (0:ℝ)..T,waveSum w ω t)=∑'i,∫t in (0:ℝ)..T,waveCell w ω i t:=by
    simp only [waveSum,intervalIntegral.integral_of_le T0]
    symm
    apply integral_tsum_of_summable_integral_norm
    · intro i
      exact ((continuous_const.mul (continuous_oscillation (ω i))).intervalIntegrable 0 T).1
    · have J(i:I):(∫t,‖waveCell w ω i t‖ ∂(volume.restrict (Ioc 0 T)))=
          (volume.restrict (Ioc 0 T)).real univ*w i:=by
        simp [waveCell_norm w ω P,MeasureTheory.integral_const,smul_eq_mul]
      simp_rw [J]
      exact S.mul_left _
  rw [E,←tsum_const_smul'']
  apply tsum_congr
  intro i
  unfold atomAverage waveCell
  rw [intervalIntegral.integral_const_mul]
  simp only [Algebra.smul_def]
  ring

def stationaryWave(w ω:I→ℝ)(i:I):ℝ:=if ω i=0 then w i else 0

lemma stationaryWave_nonneg(w ω:I→ℝ)(P:∀i,0≤w i)(i:I):0≤stationaryWave w ω i:=by
  unfold stationaryWave
  split <;>simp [P]

lemma stationaryWave_summable(w ω:I→ℝ)(P:∀i,0≤w i)(S:Summable w):Summable (stationaryWave w ω):=
  S.of_nonneg_of_le (stationaryWave_nonneg w ω P)
    (fun i=>by unfold stationaryWave;split <;>simp [P])

theorem actual_avgWave_limit(w ω:I→ℝ)(P:∀i,0≤w i)(S:Summable w):
    Tendsto (avgWave w ω) atTop (𝓝 ((∑'i,stationaryWave w ω i:ℝ):ℂ)):=by
  have H(i:I):Tendsto (fun T:ℝ=>(w i:ℂ)*atomAverage (ω i) T) atTop
      (𝓝 (stationaryWave w ω i:ℂ)):=by
    have J:=(actual_atom_limit (ω i)).const_mul (w i:ℂ)
    by_cases K:ω i=0 <;>simpa [stationaryWave,K] using J
  have J:=tendsto_tsum_of_dominated_convergence S H (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T Q
    intro i
    rw [Complex.norm_mul,Complex.norm_real,Real.norm_of_nonneg (P i)]
    exact mul_le_of_le_one_right (P i) (atomAverage_norm (ω i) Q))
  rw [←Complex.ofReal_tsum] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T Q
  exact (actual_avgWave_sum w ω P S Q.le).symm

def fluctuation(d:Data)(T:ℝ):ℝ:=T⁻¹*(∫t in (0:ℝ)..T,Complex.normSq (midCorrelator d t-plateau d))

def matchedWeight(d:Data)(p:Pair×Pair):ℝ:=stationaryWave (doubleWeight (nonzeroTransition d)) (differenceFreq (gap d)) p

lemma actual_fluctuation_read(d:Data)(T:ℝ):
    (fluctuation d T:ℂ)=avgWave (doubleWeight (nonzeroTransition d)) (differenceFreq (gap d)) T:=by
  unfold fluctuation avgWave
  push_cast
  rw [←intervalIntegral.integral_ofReal]
  simp_rw [actual_connected_squared]
  simp [Algebra.smul_def]

theorem actual_fluctuation_floor(d:Data):
    Tendsto (fluctuation d) atTop (𝓝 (∑'p,matchedWeight d p)):=by
  have H:=actual_avgWave_limit (doubleWeight (nonzeroTransition d)) (differenceFreq (gap d))
    (doubleWeight_nonneg _ (nonzeroTransition_nonneg d))
    (doubleWeight_summable _ (nonzeroTransition_nonneg d) (nonzeroTransition_summable d))
  have J:=Complex.continuous_re.continuousAt.tendsto.comp H
  simpa [Function.comp_def,←actual_fluctuation_read,matchedWeight] using J

lemma matchedWeight_nonneg(d:Data)(p:Pair×Pair):0≤matchedWeight d p:=
  stationaryWave_nonneg _ _ (doubleWeight_nonneg _ (nonzeroTransition_nonneg d)) p

lemma matchedWeight_summable(d:Data):Summable (matchedWeight d):=
  stationaryWave_summable _ _ (doubleWeight_nonneg _ (nonzeroTransition_nonneg d))
    (doubleWeight_summable _ (nonzeroTransition_nonneg d) (nonzeroTransition_summable d))

theorem actual_fluctuation_positive(d:Data)(p:Pair)(N:gap d p≠0)(P:0<midWeight d p):
    0<(∑'q,matchedWeight d q) ∧ (midWeight d p)^2≤∑'q,matchedWeight d q:=by
  have H:matchedWeight d (p,p)≤∑'q,matchedWeight d q:=
    (matchedWeight_summable d).le_tsum (p,p) (fun q _=>matchedWeight_nonneg d q)
  have J:matchedWeight d (p,p)=(midWeight d p)^2:=by
    simp [matchedWeight,stationaryWave,doubleWeight,differenceFreq,nonzeroTransition,N,pow_two]
  rw [J] at H
  exact ⟨(sq_pos_of_pos P).trans_le H,H⟩

#print axioms actual_avgWave_limit
#print axioms actual_fluctuation_floor
#print axioms actual_fluctuation_positive
end AdS5CFT4.SUSY.ThermalLehmann
