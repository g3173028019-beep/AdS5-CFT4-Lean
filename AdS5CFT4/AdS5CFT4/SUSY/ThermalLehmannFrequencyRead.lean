import AdS5CFT4.SUSY.ThermalLehmannCesaro
import AdS5CFT4.SUSY.ThermalLehmannGapRead

/-! The zero-gap plateau generalizes to the actual
Fourier-modulated Cesàro read at ANY real target gap.
This extracts the complete aggregate positive thermal
Lehmann gap measure from the exact real-time midpoint
correlator, without trying to split coincident transitions.
Use the same summable reference weights and single
frequency integration, not a finite spectral fit. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval

lemma oscillation_add(a b t:ℝ):
    oscillation (a+b) t=oscillation a t*oscillation b t:=by
  unfold oscillation
  rw [←Complex.exp_add]
  push_cast
  congr 1
  ring

def shiftedCell(d:Data)(ν:ℝ)(p:Pair)(t:ℝ):ℂ:=
  (midWeight d p:ℂ)*oscillation (gap d p-ν) t

lemma shiftedCell_read(d:Data)(ν:ℝ)(p:Pair)(t:ℝ):
    shiftedCell d ν p t=oscillation (-ν) t*midCell d p t:=by
  unfold shiftedCell midCell
  rw [sub_eq_add_neg,oscillation_add]
  ring

lemma shiftedCell_norm(d:Data)(ν:ℝ)(p:Pair)(t:ℝ):‖shiftedCell d ν p t‖=midWeight d p:=by
  rw [shiftedCell,norm_mul,oscillation_norm,Complex.norm_real,Real.norm_of_nonneg (midWeight_nonneg d p),mul_one]

def shiftedCorrelator(d:Data)(ν t:ℝ):ℂ:=oscillation (-ν) t*midCorrelator d t

lemma actual_shifted_read(d:Data)(ν t:ℝ):shiftedCorrelator d ν t=∑'p,shiftedCell d ν p t:=by
  unfold shiftedCorrelator midCorrelator
  rw [←tsum_mul_left]
  exact tsum_congr (fun p=>(shiftedCell_read d ν p t).symm)

def frequencyAverage(d:Data)(ν T:ℝ):ℂ:=T⁻¹ • ∫t in 0..T,shiftedCorrelator d ν t

def frequencyCell(d:Data)(ν:ℝ)(p:Pair)(T:ℝ):ℂ:=(midWeight d p:ℂ)*atomAverage (gap d p-ν) T

lemma frequency_cell_integral(d:Data)(ν:ℝ)(p:Pair)(T:ℝ):
    T⁻¹ • (∫t in 0..T,shiftedCell d ν p t)=frequencyCell d ν p T:=by
  unfold shiftedCell frequencyCell atomAverage
  rw [intervalIntegral.integral_const_mul]
  simp only [Algebra.smul_def]
  ring

theorem actual_frequency_integral(d:Data)(ν:ℝ){T:ℝ}(H:0<T):
    frequencyAverage d ν T=∑'p,frequencyCell d ν p T:=by
  have M:(∫t in 0..T,shiftedCorrelator d ν t)=∑'p,∫t in 0..T,shiftedCell d ν p t:=by
    simp only [intervalIntegral.integral_of_le H.le,actual_shifted_read]
    symm
    apply integral_tsum_of_summable_integral_norm
    · intro p
      exact ((continuous_const.mul (continuous_oscillation (gap d p-ν))).intervalIntegrable 0 T).1
    · have S:=finite_interval_norms d T
      simp_rw [midCell_norm] at S
      simp_rw [shiftedCell_norm]
      exact S
  unfold frequencyAverage
  rw [M,←tsum_const_smul'']
  exact tsum_congr (fun p=>frequency_cell_integral d ν p T)

def selectedGapWeight(d:Data)(ν:ℝ)(p:Pair):ℂ:=if gap d p=ν then (midWeight d p:ℂ) else 0

lemma selected_gap_limit(d:Data)(ν:ℝ)(p:Pair):
    Tendsto (frequencyCell d ν p) atTop (𝓝 (selectedGapWeight d ν p)):=by
  have H:Tendsto (fun T:ℝ=>(midWeight d p:ℂ)*atomAverage (gap d p-ν) T) atTop
      (𝓝 ((midWeight d p:ℂ)*(if gap d p-ν=0 then 1 else 0))):=
    (actual_atom_limit (gap d p-ν)).const_mul (midWeight d p:ℂ)
  change Tendsto (fun T:ℝ=>(midWeight d p:ℂ)*atomAverage (gap d p-ν) T) atTop _
  have J:(midWeight d p:ℂ)*(if gap d p-ν=0 then 1 else 0)=selectedGapWeight d ν p:=by
    unfold selectedGapWeight
    by_cases G:gap d p=ν <;>simp [sub_eq_zero,G]
  rwa [J] at H

lemma frequencyCell_bound(d:Data)(ν:ℝ)(p:Pair){T:ℝ}(H:0<T):‖frequencyCell d ν p T‖≤midWeight d p:=by
  unfold frequencyCell
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (midWeight_nonneg d p)]
  exact mul_le_of_le_one_right (midWeight_nonneg d p) (atomAverage_norm _ H)

theorem actual_frequency_limit(d:Data)(ν:ℝ):
    Tendsto (frequencyAverage d ν) atTop (𝓝 (∑'p,selectedGapWeight d ν p)):=by
  have H:=tendsto_tsum_of_dominated_convergence (actual_midWeight_summable d)
    (fun p=>selected_gap_limit d ν p)
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with T Tpos
        intro p;exact frequencyCell_bound d ν p Tpos)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T Tpos
  exact (actual_frequency_integral d ν Tpos).symm

theorem actual_frequency_mass(d:Data)(ν:ℝ):
    (∑'p,selectedGapWeight d ν p)=
      (exp (-d.beta*ν/2)*spectralMass d ν:ℝ):=by
  classical
  have J:exp (-d.beta*ν/2)*spectralMass d ν=
      ∑'p:Pair,if gap d p=ν then midWeight d p else 0:=by
    unfold spectralMass
    rw [←tsum_mul_left]
    have K:(∑'p:GapFiber d ν,exp (-d.beta*ν/2)*weight d p.val)=∑'p:GapFiber d ν,midWeight d p.val:=by
      apply tsum_congr
      intro p
      rw [midWeight,p.property,mul_comm]
    rw [K]
    change (∑'p:({p:Pair|gap d p=ν}:Set Pair),midWeight d p.val)=_
    exact (tsum_subtype {p:Pair|gap d p=ν} (midWeight d)).trans (tsum_congr (fun p=>rfl))
  rw [J,Complex.ofReal_tsum]
  apply tsum_congr
  intro p
  by_cases G:gap d p=ν <;>simp [selectedGapWeight,G]

theorem actual_frequency_inverse(d:Data)(ν:ℝ):
    Tendsto (fun T=>(exp (d.beta*ν/2):ℂ)*frequencyAverage d ν T) atTop (𝓝 (spectralMass d ν:ℂ)):=by
  have H:=actual_frequency_limit d ν
  rw [actual_frequency_mass] at H
  have J:=H.const_mul (exp (d.beta*ν/2):ℂ)
  have W:exp (d.beta*ν/2)*(exp (-d.beta*ν/2)*spectralMass d ν)=spectralMass d ν:=by
    rw [←mul_assoc,←exp_add,show d.beta*ν/2 + -d.beta*ν/2=0 by ring,exp_zero,one_mul]
  have E:(exp (d.beta*ν/2):ℂ)*((exp (-d.beta*ν/2)*spectralMass d ν:ℝ):ℂ)=
      (spectralMass d ν:ℂ):=by exact_mod_cast W

  rwa [E] at J

#print axioms actual_frequency_integral
#print axioms actual_frequency_mass
#print axioms actual_frequency_inverse
end AdS5CFT4.SUSY.ThermalLehmann
