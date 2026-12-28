import AdS5CFT4.Gauge.MassThermalBFLog
import AdS5CFT4.Gauge.MassThermalUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual zero-momentum BF three-leg thermal contact density.
The earlier regular Euler branch and its quantitative endpoint
bound are reused, not a guessed common radial function. Its
three-leg integral is absolutely convergent despite logarithmic
BF source terms; positivity is a true measured integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalCubic
open Real Set MeasureTheory Filter
open AdS5CFT4.Gauge.MassThermal
open scoped Interval Topology
def g(x:ℝ):ℝ:=gauss (1/2) (1-x)
def contactKernel(x:ℝ):ℝ:=x^(-(1/2):ℝ)*g x^3
def contactNumber:ℝ:=∫x in (0:ℝ)..1,contactKernel x

theorem actual_gauss_positive {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):0<g x:=by
  unfold g
  exact gauss_positive (by norm_num) (by norm_num) ⟨sub_pos.mpr hx.2,by linarith [hx.1]⟩
theorem actual_gauss_bound {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):
    g x≤(22/π)*x^(-(1/12):ℝ):=by
  have E:=exact_BF_error hx.1 hx.2
  rw [exact_refIntegral hx.1] at E
  have S:normBeta (1/2)=π:=by
    unfold normBeta
    rw [show (1:ℝ)-1/2=1/2 by norm_num,Gamma_one_half_eq,←pow_two,sq_sqrt pi_pos.le]
  have U:sqrt (1+x)≤2:=by
    have H:=sqrt_le_sqrt (show 1+x≤4 by linarith [hx.2])
    norm_num at H
    exact H
  have L:log (1+sqrt (1+x))≤2:=by
    have J:=log_le_sub_one_of_pos (show 0<1+sqrt (1+x) by positivity)
    linarith
  have p:0<x^(-(1/12):ℝ):=rpow_pos_of_pos hx.1 _
  have h:=log_le_sub_one_of_pos p
  rw [log_rpow hx.1] at h
  have O:1≤x^(-(1/12):ℝ):=by
    simpa using rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (show (-(1/12):ℝ)≤0 by norm_num)
  unfold g gauss
  rw [S]
  apply (div_le_iff₀ pi_pos).2
  have J:integralMode (1/2) 0 (1-x)≤ -log x+10:=by linarith [E.2,L]
  calc
    _≤-log x+10:=J
    _≤22*x^(-(1/12):ℝ):=by linarith [h,O]
    _=22/π*x^(-(1/12):ℝ)*π:=by field_simp [pi_ne_zero] <;>ring

theorem contact_positive {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):0<contactKernel x:=by
  have G:=actual_gauss_positive hx
  have p:=rpow_pos_of_pos hx.1 (-(1/2):ℝ)
  unfold contactKernel;positivity

theorem contact_bound {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):
    contactKernel x≤(22/π)^3*x^(-(3/4):ℝ):=by
  have G:=actual_gauss_positive hx
  have A:=actual_gauss_bound hx
  have P:=pow_le_pow_left₀ G.le A 3
  unfold contactKernel
  calc
    _≤x^(-(1/2):ℝ)*((22/π)*x^(-(1/12):ℝ))^3:=
      mul_le_mul_of_nonneg_left P (rpow_nonneg hx.1.le _)
    _=(22/π)^3*x^(-(3/4):ℝ):=by
      have Z:(x^(-(1/12):ℝ))^3=x^(-(1/4):ℝ):=by
        rw [←rpow_natCast,←rpow_mul hx.1.le]
        norm_num
      rw [mul_pow,Z]
      calc
        _=(22/π)^3*(x^(-(1/2):ℝ)*x^(-(1/4):ℝ)):=by ring
        _=_:=by rw [←rpow_add hx.1];norm_num

theorem contact_cont:ContinuousOn contactKernel (Ioo (0:ℝ) 1):=by
  intro x hx
  have C:=((gauss_jet (show 0<(1/2:ℝ) by norm_num) (show (1/2:ℝ)<1 by norm_num)
    (show 1-x<1 by linarith [hx.1])).comp x ((hasDerivAt_id' x).const_sub 1)).continuousAt
  have G:ContinuousAt g x:=C
  unfold contactKernel
  exact ((continuousAt_id.rpow_const (Or.inl hx.1.ne')).mul (G.pow 3)).continuousWithinAt

theorem contact_integrable:IntervalIntegrable contactKernel volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo]
  have I:IntervalIntegrable (fun x:ℝ=>x^(-(3/4):ℝ)) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have J:IntegrableOn (fun x:ℝ=>(22/π)^3*x^(-(3/4):ℝ)) (Ioo 0 1):=
    (I.1.mono_set Ioo_subset_Ioc_self).const_mul _
  apply J.mono' (contact_cont.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (contact_positive hx).le]
  exact contact_bound hx
theorem actual_contact_number_positive:0<contactNumber:=by
  unfold contactNumber
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  have I:IntegrableOn contactKernel (Ioo (0:ℝ) 1):=contact_integrable.1.mono_set Ioo_subset_Ioc_self
  apply (integral_pos_iff_support_of_nonneg_ae _ I).mpr
  · have S:Ioo (0:ℝ) 1⊆Function.support contactKernel:=fun x hx=>(contact_positive hx).ne'
    have V:0<volume.restrict (Ioo (0:ℝ) 1) (Ioo 0 1):=by
      rw [Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo];norm_num
    exact V.trans_le (measure_mono S)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (contact_positive hx).le
#print axioms actual_gauss_bound
#print axioms contact_integrable
#print axioms actual_contact_number_positive
end AdS5CFT4.Gauge.ThermalCubic
