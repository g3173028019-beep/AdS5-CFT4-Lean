import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Dabholkar–Putrov–Witten arXiv:2004.14387v3 eqs.(3.3)–(3.4).
Actual incomplete-gamma tail for the nonholomorphic Vafa–Witten
CP² correction, with real flux parameter k (integer or half-integer).
The class-number holomorphic part and its physical interpretation
are independent inputs. -/
namespace AdS5CFT4.Localization.VWCP2
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def tailKernel (k t:ℝ) :=
  t^(-3/2:ℝ)*Real.exp (-4*Real.pi*k^2*t)

noncomputable def tail (k y:ℝ) := ∫t in Ioi y,tailKernel k t
noncomputable def beta (t:ℝ) := (1/(16*Real.pi))*(∫u in Ioi (1:ℝ),u^(-3/2:ℝ)*Real.exp (-u*t))

theorem tail_measurable (k:ℝ) : Measurable (tailKernel k) := by
  unfold tailKernel;fun_prop

theorem tail_contAt (k:ℝ) {y:ℝ} (hy:0<y) : ContinuousAt (tailKernel k) y := by
  unfold tailKernel
  exact ((continuous_id.continuousAt).rpow_const (Or.inl hy.ne')).mul (by fun_prop)

theorem tail_integrable (k:ℝ) {y:ℝ} (hy:0<y) : IntegrableOn (tailKernel k) (Ioi y) := by
  have H:=integrableOn_Ioi_rpow_of_lt (a:=(-3/2:ℝ)) (by norm_num) hy
  apply H.mono' (tail_measurable k).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0:0<t:=hy.trans ht
  unfold tailKernel
  rw [Real.norm_of_nonneg (by positivity)]
  have H : 0≤4*Real.pi*k^2*t := by positivity
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))

theorem tail_nonneg (k:ℝ) {y:ℝ} (hy:0<y) : 0≤tail k y := by
  unfold tail tailKernel
  apply MeasureTheory.integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0:0<t:=hy.trans ht
  positivity

theorem tail_deriv (k:ℝ) {y:ℝ} (hy:0<y) :
    HasDerivAt (tail k) (-tailKernel k y) y := by
  have H:=integral_hasDerivAt_right (f:=tailKernel k) (a:=y)
    (show IntervalIntegrable (tailKernel k) volume y y from by simp) (tail_measurable k).aestronglyMeasurable.stronglyMeasurableAtFilter
    (tail_contAt k hy)
  have D:=H.const_sub (tail k y)
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with t ht
  change tail k t=tail k y-(∫u in y..t,tailKernel k u)
  have Q:=integral_Ioi_sub_Ioi' (tail_integrable k hy) (tail_integrable k ht)
  unfold tail
  linarith

theorem tail_bound (k:ℝ) {y:ℝ} (hy:0<y) :
    tail k y≤2*y^(-1/2:ℝ)*Real.exp (-4*Real.pi*k^2*y) := by
  have H:=integrableOn_Ioi_rpow_of_lt (a:=(-3/2:ℝ)) (by norm_num) hy
  have F : IntegrableOn (fun t:ℝ=>Real.exp (-4*Real.pi*k^2*y)*t^(-3/2:ℝ)) (Ioi y) := H.const_mul _
  calc
    _ ≤ ∫t in Ioi y,Real.exp (-4*Real.pi*k^2*y)*t^(-3/2:ℝ) := by
      apply integral_mono_ae (tail_integrable k hy) F
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0:0<t:=hy.trans ht
      unfold tailKernel
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by have Q:=mul_le_mul_of_nonneg_left ht.le (show 0≤4*Real.pi*k^2 by positivity);linarith)) (by positivity)
    _ = _ := by
      rw [MeasureTheory.integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hy]
      norm_num
      ring

theorem tail_zero {y:ℝ} (hy:0<y) : tail 0 y=2*y^(-1/2:ℝ) := by
  unfold tail tailKernel
  simp only [zero_pow (by decide:2≠0),mul_zero,zero_mul,Real.exp_zero,mul_one]
  rw [integral_Ioi_rpow_of_lt (by norm_num) hy]
  norm_num
  ring

theorem beta_tail (k:ℝ) {y:ℝ} (hy:0<y) :
    2*y^(-1/2:ℝ)*beta (4*Real.pi*k^2*y)=tail k y/(8*Real.pi) := by
  have H:=integral_comp_mul_left_Ioi' (tailKernel k) (1:ℝ) hy
  have E : (∫u in Ioi (1:ℝ),tailKernel k (y*u)) =
      y^(-3/2:ℝ)*(∫u in Ioi (1:ℝ),u^(-3/2:ℝ)*Real.exp (-u*(4*Real.pi*k^2*y))) := by
    rw [←MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    unfold tailKernel
    rw [Real.mul_rpow hy.le (zero_le_one.trans hu.out.le)]
    rw [mul_assoc]
    congr 2 <;> ring
  unfold beta tail
  rw [mul_one] at H
  rw [E,smul_eq_mul] at H
  have F : y*y^(-3/2:ℝ)=y^(-1/2:ℝ) := by
    calc _=y^(1:ℝ)*y^(-3/2:ℝ):=by rw [Real.rpow_one]
      _=y^(-1/2:ℝ):=by rw [←Real.rpow_add hy];norm_num
  rw [←H,←mul_assoc y (y^(-3/2:ℝ)),F]
  ring

#print axioms tail_deriv
#print axioms tail_bound
#print axioms beta_tail
end AdS5CFT4.Localization.VWCP2
