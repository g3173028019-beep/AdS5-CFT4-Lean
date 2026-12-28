import AdS5CFT4.Protected.BulkSourceNormalization
import AdS5CFT4.Protected.ExtremalContactObstruction
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Critical AdS₅ scalar: the genuine logarithmic source coefficient
At m²L²=−4 the unit-mass approximate identity for Δ>2 breaks down. Instead
the truncated E⁴ kernel acquires a logarithm. The exact ball mass and a
uniform first-moment bound identify the coefficient without a formal Δ→2
substitution. We choose a positive z² log(1/z) source. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BF
open MeasureTheory Set Metric Real Filter
open scoped Topology

def rho (z r:ℝ) := (z^2+r^2)⁻¹^2
def mass (z R:ℝ) := ∫ u in ball (0:E4) R,rho z ‖u‖
def M1 (z R:ℝ) := ∫ u in ball (0:E4) R,‖u‖*rho z ‖u‖

theorem polar_ball (f : ℝ→ℝ) (R:ℝ) :
    (∫ u in ball (0:E4) R,f ‖u‖)=2*π^2*(∫ r in Ioo (0:ℝ) R,r^3*f r) := by
  have e (u:E4) : (ball (0:E4) R).indicator (fun v=>f ‖v‖) u=(Iio R).indicator f ‖u‖ := by
    simp [Set.indicator,Metric.mem_ball]
  rw [←integral_indicator measurableSet_ball];simp_rw [e];rw [integral_fun_norm_addHaar volume,
    show Module.finrank ℝ E4=4 by simp [E4,E],Contact.ball4_real (0:E4) zero_lt_one]
  have er (r:ℝ) : r^(4-1:ℕ) • (Iio R).indicator f r=(Iio R).indicator (fun s:ℝ=>s^3*f s) r := by
    by_cases h:r<R <;> simp [Set.indicator,h,smul_eq_mul]
  simp_rw [er];rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    show Iio R ∩ Ioi (0:ℝ)=Ioo 0 R by ext r;simp [and_comm]]
  norm_num [smul_eq_mul,nsmul_eq_mul];ring

private def primitive (z r:ℝ) := (log (z^2+r^2)+z^2/(z^2+r^2))/2
private lemma primD {z:ℝ} (hz:0<z) (r:ℝ) :
    HasDerivAt (primitive z) (r^3*rho z r) r := by
  have Q : 0<z^2+r^2:=by positivity
  have h := (hasDerivAt_pow 2 r).const_add (z^2)
  have H := ((h.log Q.ne').add ((hasDerivAt_const r (z^2)).div h Q.ne')).div_const 2
  unfold primitive;convert H using 1 <;> first | rfl | (unfold rho;simp;field_simp [Q.ne'];ring)

def remainder (R z:ℝ) := (log (z^2+R^2)+z^2/(z^2+R^2)-1)/2

theorem mass_exact {z R:ℝ} (hz:0<z) (hR:0<R) :
    mass z R=2*π^2*(-log z+remainder R z) := by
  rw [mass,polar_ball,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hR.le]
  have g : Continuous (fun r:ℝ=>r^3*rho z r) := by unfold rho;fun_prop (disch:=first | positivity | (intro s;positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>primD hz r) (g.intervalIntegrable _ _)]
  unfold primitive remainder
  simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero,log_pow,div_self (pow_ne_zero 2 hz.ne')]
  ring

theorem first_moment {z R:ℝ} (hz:0<z) (hR:0<R) : M1 z R ≤ 2*π^2*R := by
  rw [M1,polar_ball (fun s=>s*rho z s)];apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hLe (r:ℝ): r^3*(r*rho z r)≤1 := by
    unfold rho
    have a : 0<z^2+r^2:=by positivity
    have h : r^2≤z^2+r^2 := by linarith [sq_nonneg z]
    have hh := pow_le_pow_left₀ (sq_nonneg r) h 2
    rw [inv_pow,←div_eq_mul_inv];field_simp [a.ne'];nlinarith only [hh]
  have F : Continuous (fun r:ℝ=>r^3*(r*rho z r)) := by unfold rho;fun_prop (disch:=first | positivity | (intro s;positivity))
  calc _≤∫ _ in Ioo (0:ℝ) R, (1:ℝ) := setIntegral_mono_on (F.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
         (integrableOn_const (by finiteness)) measurableSet_Ioo (fun r _=>hLe r)
       _=_ := by rw [setIntegral_const,Real.volume_real_Ioo_of_le hR.le];simp

theorem inv_log_limit : Tendsto (fun z:ℝ=>(-log z)⁻¹) (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero)

theorem normalized_mass {R:ℝ} (hR:0<R) :
    Tendsto (fun z=>mass z R/(2*π^2*(-log z))) (𝓝[>] 0) (𝓝 1) := by
  have hC : ContinuousAt (remainder R) 0 := by unfold remainder;fun_prop (disch:=first | positivity | simp [hR.ne'])
  have hE := hC.continuousWithinAt.tendsto (s:=Ioi 0) |>.mul inv_log_limit
  rw [mul_zero] at hE
  have H:=tendsto_const_nhds (x:= (1:ℝ)) |>.add hE
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with z hz h1
  have h0 : 0<z:=hz
  have n := (Real.log_neg h0 (show z<1 from h1)).ne
  rw [mass_exact h0 hR];field_simp [pi_pos.ne',n];ring

end AdS5CFT4.Protected.Witten.BF
#print axioms AdS5CFT4.Protected.Witten.BF.normalized_mass
#print axioms AdS5CFT4.Protected.Witten.BF.first_moment
