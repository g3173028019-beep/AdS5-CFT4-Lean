import AdS5CFT4.SUSY.ThermalLehmannRegular
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Single real-time frequency, with the actual
continuous-time Cesàro measure. Prove the normalized
integral, uniform norm ≤1, and its large-T limit.
This distinguishes genuine ω=0 from nonzero phases
without introducing a discrete-time aliasing ambiguity. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval

lemma continuous_oscillation(ω:ℝ):Continuous (oscillation ω):=by
  unfold oscillation
  fun_prop

def atomAverage(ω T:ℝ):ℂ:=T⁻¹ • ∫t in 0..T,oscillation ω t

theorem atomAverage_norm(ω:ℝ){T:ℝ}(H:0<T):‖atomAverage ω T‖≤1:=by
  unfold atomAverage
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr H.le)]
  have A:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T)
    (f:=oscillation ω) (C:=1) (fun t _=>le_of_eq (oscillation_norm ω t))
  rw [sub_zero,abs_of_pos H,one_mul] at A
  exact (mul_le_mul_of_nonneg_left A (inv_nonneg.mpr H.le)).trans_eq (inv_mul_cancel₀ H.ne')

lemma atomAverage_zero{T:ℝ}(H:0<T):atomAverage 0 T=1:=by
  unfold atomAverage
  simp [oscillation,intervalIntegral.integral_const,H.ne',smul_smul]

def oscRate(ω:ℝ):ℂ:=-Complex.I*(ω:ℂ)

lemma oscillation_deriv(ω t:ℝ):
    HasDerivAt (oscillation ω) (oscillation ω t*oscRate ω) t:=by
  have H:HasDerivAt (fun s:ℝ=>oscRate ω*(s:ℂ)) (oscRate ω) t:=by
    have D:=Complex.ofRealCLM.hasDerivAt (x:=t)
    simpa using D.const_mul (oscRate ω)
  unfold oscillation
  exact H.cexp

lemma oscRate_ne_zero{ω:ℝ}(H:ω≠0):oscRate ω≠0:=by
  unfold oscRate
  simp [H]

def oscPrimitive(ω t:ℝ):ℂ:=(oscRate ω)⁻¹*oscillation ω t

lemma primitive_deriv{ω:ℝ}(W:ω≠0)(t:ℝ):
    HasDerivAt (oscPrimitive ω) (oscillation ω t) t:=by
  convert (oscillation_deriv ω t).const_mul (oscRate ω)⁻¹ using 1
  · rfl
  · rw [mul_comm (oscillation ω t),←mul_assoc,inv_mul_cancel₀ (oscRate_ne_zero W),one_mul]

theorem actual_atom_integral{ω:ℝ}(W:ω≠0)(T:ℝ):
    (∫t in 0..T,oscillation ω t)=oscPrimitive ω T-oscPrimitive ω 0:=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>primitive_deriv W t)
    ((continuous_oscillation ω).intervalIntegrable 0 T)

lemma atomAverage_decay{ω:ℝ}(W:ω≠0){T:ℝ}(H:0<T):
    ‖atomAverage ω T‖≤T⁻¹*(2*‖(oscRate ω)⁻¹‖):=by
  unfold atomAverage
  rw [actual_atom_integral W,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr H.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr H.le)
  unfold oscPrimitive
  have B:=norm_sub_le ((oscRate ω)⁻¹*oscillation ω T) ((oscRate ω)⁻¹*oscillation ω 0)
  simp only [norm_mul,oscillation_norm,mul_one] at B
  linarith

theorem actual_atom_limit(ω:ℝ):Tendsto (atomAverage ω) atTop (𝓝 (if ω=0 then 1 else 0)):=by
  by_cases W:ω=0
  · subst ω
    simp only [if_true]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T H
    exact (atomAverage_zero H).symm
  · rw [if_neg W]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have U:Tendsto (fun T:ℝ=>T⁻¹*(2*‖(oscRate ω)⁻¹‖)) atTop (𝓝 0):=by
      simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).mul_const (2*‖(oscRate ω)⁻¹‖)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
    · exact Eventually.of_forall fun _=>norm_nonneg _
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T H
      exact atomAverage_decay W H

#print axioms atomAverage_norm
#print axioms actual_atom_integral
#print axioms actual_atom_limit
end AdS5CFT4.SUSY.ThermalLehmann
