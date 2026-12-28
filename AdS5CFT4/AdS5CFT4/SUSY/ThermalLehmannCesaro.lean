import AdS5CFT4.SUSY.ThermalLehmannCesaroAtom
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Actual continuous-time average of the midpoint
thermal correlator. Exchange the original infinite
Lehmann sum with the finite real-time integral under its
true summable norm bound, then use dominated convergence
over the actual transition weights. No assumption of
nondegenerate energy levels, random phases, chaos or
an infinite-volume spectral density. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval ComplexConjugate

def timeAverage(d:Data)(T:ℝ):ℂ:=T⁻¹ • ∫t in 0..T,midCorrelator d t
def averageCell(d:Data)(p:Pair)(T:ℝ):ℂ:=(midWeight d p:ℂ)*atomAverage (gap d p) T

lemma continuous_midCell(d:Data)(p:Pair):Continuous (midCell d p):=
  continuous_const.mul (continuous_oscillation (gap d p))

lemma cell_average_integral(d:Data)(p:Pair)(T:ℝ):
    T⁻¹ • (∫t in 0..T,midCell d p t)=averageCell d p T:=by
  unfold midCell averageCell atomAverage
  rw [intervalIntegral.integral_const_mul]
  simp only [Algebra.smul_def]
  ring

lemma finite_interval_norms(d:Data)(T:ℝ):
    Summable (fun p:Pair=>∫t,‖midCell d p t‖ ∂(volume.restrict (Ioc 0 T))):=by
  have H(p:Pair):∫t,‖midCell d p t‖ ∂(volume.restrict (Ioc 0 T))=
      (volume.restrict (Ioc 0 T)).real univ*midWeight d p:=by
    simp [midCell_norm,MeasureTheory.integral_const,smul_eq_mul]
  simp_rw [H]
  exact (actual_midWeight_summable d).mul_left _

theorem actual_time_integral_sum(d:Data){T:ℝ}(H:0≤T):
    (∫t in 0..T,midCorrelator d t)=∑'p,∫t in 0..T,midCell d p t:=by
  simp only [intervalIntegral.integral_of_le H,midCorrelator]
  symm
  apply integral_tsum_of_summable_integral_norm
  · intro p
    exact ((continuous_midCell d p).intervalIntegrable 0 T).1
  · exact finite_interval_norms d T

theorem actual_time_average(d:Data){T:ℝ}(H:0<T):
    timeAverage d T=∑'p,averageCell d p T:=by
  unfold timeAverage
  rw [actual_time_integral_sum d H.le,←tsum_const_smul'']
  exact tsum_congr (fun p=>cell_average_integral d p T)

def plateauWeight(d:Data)(p:Pair):ℂ:=if gap d p=0 then (midWeight d p:ℂ) else 0
def plateau(d:Data):ℂ:=∑'p,plateauWeight d p

lemma averageCell_bound(d:Data)(p:Pair){T:ℝ}(H:0<T):‖averageCell d p T‖≤midWeight d p:=by
  unfold averageCell
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (midWeight_nonneg d p)]
  exact mul_le_of_le_one_right (midWeight_nonneg d p) (atomAverage_norm _ H)

lemma actual_averageCell_limit(d:Data)(p:Pair):
    Tendsto (averageCell d p) atTop (𝓝 (plateauWeight d p)):=by
  have H:Tendsto (fun T:ℝ=>(midWeight d p:ℂ)*atomAverage (gap d p) T) atTop
      (𝓝 ((midWeight d p:ℂ)*(if gap d p=0 then 1 else 0))):=
    (actual_atom_limit (gap d p)).const_mul (midWeight d p:ℂ)
  change Tendsto (fun T:ℝ=>(midWeight d p:ℂ)*atomAverage (gap d p) T) atTop _
  have J:(midWeight d p:ℂ)*(if gap d p=0 then 1 else 0)=plateauWeight d p:=by
    unfold plateauWeight
    split <;> simp [*]
  rwa [J] at H

theorem actual_thermal_plateau(d:Data):Tendsto (timeAverage d) atTop (𝓝 (plateau d)):=by
  have H:=tendsto_tsum_of_dominated_convergence (actual_midWeight_summable d)
    (fun p=>actual_averageCell_limit d p)
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with T Tpos
        intro p;exact averageCell_bound d p Tpos)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T Tpos
  exact (actual_time_average d Tpos).symm

lemma plateauWeight_read(d:Data)(p:Pair):plateauWeight d p=if gap d p=0 then (weight d p:ℂ) else 0:=by
  by_cases G:gap d p=0 <;>simp [plateauWeight,midWeight,G]

theorem plateau_zero_gap(d:Data):plateau d=(spectralMass d 0:ℂ):=by
  classical
  have H: spectralMass d 0=∑'p:Pair,if gap d p=0 then weight d p else 0:=by
    unfold spectralMass
    change (∑'p:({p:Pair|gap d p=0}:Set Pair),weight d p.val)=_
    exact (tsum_subtype {p:Pair|gap d p=0} (weight d)).trans
      (tsum_congr (fun p=>rfl))
  unfold plateau
  rw [H,Complex.ofReal_tsum]
  apply tsum_congr
  intro p
  rw [plateauWeight_read]
  by_cases G:gap d p=0 <;> simp [G]

theorem actual_thermal_plateau_positive(d:Data):0≤(plateau d).re:=by
  rw [plateau_zero_gap,Complex.ofReal_re]
  exact spectral_nonneg d 0

#print axioms actual_time_integral_sum
#print axioms actual_thermal_plateau
#print axioms plateau_zero_gap
end AdS5CFT4.SUSY.ThermalLehmann
