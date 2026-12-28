import AdS5CFT4.Gauge.RindlerWedge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! The boost time period is fixed by the actual smooth Euclidean
tip. r=L cosh χ makes the exact positive radial measure L dχ,
so the geometric no-cone test gives β=2πL without use of a planar
black-brane temperature or an assumed boundary KMS period. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Set Filter MeasureTheory Asymptotics
open scoped Topology Interval
def tipR(L χ:ℝ):ℝ:=L*cosh χ
def tipMeasure(L χ:ℝ):ℝ:=sqrt ((deriv (tipR L) χ)^2/lapse L (tipR L χ))
def tipCircle(L β χ:ℝ):ℝ:=β*sqrt (lapse L (tipR L χ))
def tipLength(L χ:ℝ):ℝ:=∫x in 0..χ,tipMeasure L x
theorem tip_jet (L χ:ℝ):HasDerivAt (tipR L) (L*sinh χ) χ:=(hasDerivAt_cosh χ).const_mul L
theorem tip_lapse {L:ℝ}(lp:0<L)(χ:ℝ):lapse L (tipR L χ)=sinh χ^2:=by
  unfold tipR lapse
  field_simp [lp.ne']
  linear_combination cosh_sq_sub_sinh_sq χ
theorem actual_radial_measure {L χ:ℝ}(lp:0<L)(p:0<χ):tipMeasure L χ=L:=by
  unfold tipMeasure
  rw [(tip_jet L χ).deriv,tip_lapse lp]
  have sp:sinh χ≠0:=(sinh_pos_iff.mpr p).ne'
  rw [mul_pow,mul_div_assoc,div_self (pow_ne_zero 2 sp),mul_one,sqrt_sq lp.le]
theorem actual_tip_length {L χ:ℝ}(lp:0<L)(p:0<χ):tipLength L χ=L*χ:=by
  unfold tipLength
  rw [intervalIntegral.integral_congr_Ioo_of_le p.le (fun x hx=>actual_radial_measure lp hx.1)]
  simp [mul_comm]
theorem actual_tip_circle {L χ:ℝ}(lp:0<L)(p:0<χ)(β:ℝ):tipCircle L β χ=β*sinh χ:=by
  rw [tipCircle,tip_lapse lp,sqrt_sq (sinh_pos_iff.mpr p).le]
theorem circle_limit {L:ℝ}(lp:0<L)(β:ℝ):
    Tendsto (fun χ=>tipCircle L β χ/tipLength L χ) (𝓝[>] (0:ℝ)) (𝓝 (β/L)):=by
  have H:Real.sinh ~[𝓝[>] (0:ℝ)] (fun x=>x):=Real.isEquivalent_sinh.mono nhdsWithin_le_nhds
  have nz:∀ᶠ χ:ℝ in 𝓝[>] (0:ℝ),(fun x=>x) χ≠0:=by
    filter_upwards [self_mem_nhdsWithin] with χ hp
    exact (show 0<χ from hp).ne'
  have C:=((isEquivalent_iff_tendsto_one nz).mp H).const_mul (β/L)
  rw [mul_one] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with χ hp
  change 0<χ at hp
  rw [actual_tip_circle lp hp,actual_tip_length lp hp]
  simp only [Pi.div_apply]
  field_simp [lp.ne',hp.ne'] <;>ring
theorem genuine_period {L:ℝ}(lp:0<L)(β:ℝ):
    Tendsto (fun χ=>tipCircle L β χ/tipLength L χ) (𝓝[>] (0:ℝ)) (𝓝 (2*π)) ↔ β=2*π*L:=by
  constructor
  · intro H
    exact (div_eq_iff lp.ne').mp (tendsto_nhds_unique (circle_limit lp β) H)
  · rintro rfl
    convert circle_limit lp (2*π*L) using 2
    field_simp [lp.ne']
#print axioms actual_tip_length
#print axioms genuine_period
end AdS5CFT4.Gauge.Rindler
