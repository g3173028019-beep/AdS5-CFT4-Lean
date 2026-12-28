import AdS5CFT4.Perturbative.BESBesselBounds
import AdS5CFT4.Perturbative.BESBoseMoments
/-! # Actual real BES even and odd main kernels.
Use the positive-interval Bessel products in Beisert--Eden--Staudacher,
hep-th/0610251v2 (A.1), the same ordinary Bessel modes already used in
the independently controlled dressing coefficient. The weak limits
below come with global real-argument bounds sufficient for the
unbounded thermal convolution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
def bessel0 (x:ℝ):ℝ:=(1/π)*(∫θ in (0:ℝ)..π,cos (2*x*cos θ))
theorem bessel0_zero:bessel0 0=1:=by unfold bessel0;norm_num <;>field_simp [pi_ne_zero]
theorem bessel0_bound (x:ℝ):|bessel0 x|≤1:=by
  have H:=angular_abs 0 (fun t=>cos (2*x*cos t)) (by fun_prop) 1 (fun t=>abs_cos_le_one _)
  simp [angWeight,mass] at H
  unfold bessel0;rw [abs_mul,abs_of_nonneg (by positivity)]
  calc _≤(1/π)*π:=mul_le_mul_of_nonneg_left H (by positivity)
       _=_:=by field_simp [pi_ne_zero]
theorem bessel0_deficit (x:ℝ):|bessel0 x-1|≤2*x^2:=by
  have H:=angular_abs 0 (fun t=>cos (2*x*cos t)-1) (by fun_prop) (2*x^2) (cos_deficit x)
  simp [angWeight,mass] at H
  rw [intervalIntegral.integral_sub ((show Continuous (fun t=>cos (2*x*cos t)) by fun_prop).intervalIntegrable _ _) intervalIntegrable_const] at H
  simp at H
  have E:bessel0 x-1=(1/π)*((∫θ in (0:ℝ)..π,cos (2*x*cos θ))-π):=by unfold bessel0;field_simp [pi_ne_zero] <;>ring
  rw [E,abs_mul,abs_of_nonneg (by positivity)]
  calc _≤(1/π)*(2*x^2*π):=mul_le_mul_of_nonneg_left H (by positivity)
       _=_:=by field_simp [pi_ne_zero]
theorem bessel1_bound (x:ℝ):|bessel1 x|≤1:=by
  have H:=angular_abs 0 (fun t=>cos t*sin (2*x*cos t)) (by fun_prop) 1 (fun t=>by
    rw [abs_mul];exact (mul_le_mul (abs_cos_le_one _) (abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num))
  simp [angWeight,mass] at H
  unfold bessel1;rw [abs_mul,abs_of_nonneg (by positivity)]
  calc _≤(1/π)*π:=mul_le_mul_of_nonneg_left H (by positivity)
       _=_:=by field_simp [pi_ne_zero]
theorem bessel1_small (x:ℝ):|bessel1 x|≤|x|:=by rw [bessel1_poisson,abs_mul];simpa using mul_le_mul_of_nonneg_left (j1_bound x) (abs_nonneg x)
theorem bessel1_zero:bessel1 0=0:=by rw [bessel1_poisson,zero_mul]
theorem j1_deficit (x:ℝ):|j1Scaled x-1|≤2*x^2:=by
  have H:=mul_le_mul_of_nonneg_left (raw_deficit 1 x) (show 0≤2/π by positivity)
  rw [mass_read1] at H
  have E:j1Scaled x-1=(2/π)*(rawJ 1 x-π/2):=by unfold j1Scaled;field_simp [pi_ne_zero] <;>ring
  rw [E,abs_mul,abs_of_nonneg (by positivity)]
  convert H using 1;field_simp [pi_ne_zero] <;>ring
theorem continuous_bessel0:Continuous bessel0:=by
  unfold bessel0
  have E:Continuous (fun p:ℝ×ℝ=>cos (2*p.1*cos p.2)):=by fun_prop
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' E _ _)
theorem continuous_bessel1:Continuous bessel1:=by
  have E:bessel1=fun x=>x*j1Scaled x:=funext bessel1_poisson
  rw [E];exact continuous_id.mul continuous_j1
theorem weighted_abs (f:ℝ→ℝ) (F:Continuous f) (m:ℕ) (C:ℝ)
    (H:∀r:ℝ,r∈Icc 0 1→|f r|≤C*r^m):
    |∫r in (0:ℝ)..1,f r|≤C/((m:ℝ)+1):=by
  calc _≤∫r in (0:ℝ)..1,|f r|:=intervalIntegral.abs_integral_le_integral_abs (by norm_num)
       _≤∫r in (0:ℝ)..1,C*r^m:=intervalIntegral.integral_mono_on (by norm_num) (F.abs.intervalIntegrable _ _)
         ((show Continuous (fun r:ℝ=>C*r^m) by fun_prop).intervalIntegrable _ _) H
       _=_:=by rw [intervalIntegral.integral_const_mul,integral_pow];simp <;>ring
def K0 (g t s:ℝ):ℝ:=∫r in (0:ℝ)..1,r*bessel0 (g*r*t)*bessel0 (g*r*s)
def K1 (g t s:ℝ):ℝ:=∫r in (0:ℝ)..1,r*bessel1 (g*r*t)*bessel1 (g*r*s)
theorem K0_bound (g t s:ℝ):|K0 g t s|≤1/2:=by
  unfold K0
  have F:Continuous (fun r:ℝ=>r*bessel0 (g*r*t)*bessel0 (g*r*s)):=by
    exact (continuous_id.mul (continuous_bessel0.comp (by fun_prop))).mul (continuous_bessel0.comp (by fun_prop))
  have E:=weighted_abs _ F 1 1 (fun r H=>by
    rw [abs_mul,abs_mul,abs_of_nonneg H.1]
    have A:=mul_le_mul_of_nonneg_left (bessel0_bound (g*r*t)) H.1
    calc _≤(r*1)*1:=mul_le_mul A (bessel0_bound _) (abs_nonneg _) (mul_nonneg H.1 (by norm_num))
         _=_:=by ring)
  norm_num at E;exact E
theorem K1_bound (g t s:ℝ):|K1 g t s|≤1/2:=by
  unfold K1
  have F:Continuous (fun r:ℝ=>r*bessel1 (g*r*t)*bessel1 (g*r*s)):=by
    exact (continuous_id.mul (continuous_bessel1.comp (by fun_prop))).mul (continuous_bessel1.comp (by fun_prop))
  have E:=weighted_abs _ F 1 1 (fun r H=>by
    rw [abs_mul,abs_mul,abs_of_nonneg H.1]
    have A:=mul_le_mul_of_nonneg_left (bessel1_bound (g*r*t)) H.1
    calc _≤(r*1)*1:=mul_le_mul A (bessel1_bound _) (abs_nonneg _) (mul_nonneg H.1 (by norm_num))
         _=_:=by ring)
  norm_num at E;exact E
theorem K1_zero_left (g s:ℝ):K1 g 0 s=0:=by simp [K1,bessel1_zero]
theorem K0_zero_zero (g:ℝ):K0 g 0 0=1/2:=by simp [K0,bessel0_zero]
theorem continuous_K0 (g:ℝ):Continuous (fun p:ℝ×ℝ=>K0 g p.1 p.2):=by
  have E:Continuous (fun q:(ℝ×ℝ)×ℝ=>q.2*bessel0 (g*q.2*q.1.1)*bessel0 (g*q.2*q.1.2)):=
    (continuous_snd.mul (continuous_bessel0.comp (by fun_prop))).mul (continuous_bessel0.comp (by fun_prop))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' E _ _
theorem continuous_K1 (g:ℝ):Continuous (fun p:ℝ×ℝ=>K1 g p.1 p.2):=by
  have E:Continuous (fun q:(ℝ×ℝ)×ℝ=>q.2*bessel1 (g*q.2*q.1.1)*bessel1 (g*q.2*q.1.2)):=
    (continuous_snd.mul (continuous_bessel1.comp (by fun_prop))).mul (continuous_bessel1.comp (by fun_prop))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' E _ _
theorem K1_small (g t s:ℝ):|K1 g t s|≤g^2* |t*s|/4:=by
  unfold K1
  have F:Continuous (fun r:ℝ=>r*bessel1 (g*r*t)*bessel1 (g*r*s)):=
    (continuous_id.mul (continuous_bessel1.comp (by fun_prop))).mul (continuous_bessel1.comp (by fun_prop))
  have E:=weighted_abs _ F 3 (g^2* |t*s|) (fun r H=>by
    rw [abs_mul,abs_mul,abs_of_nonneg H.1]
    calc _≤r* |g*r*t| * |g*r*s|:=mul_le_mul (mul_le_mul_of_nonneg_left (bessel1_small _) H.1) (bessel1_small _) (abs_nonneg _) (mul_nonneg H.1 (abs_nonneg _))
         _=_:=by simp only [abs_mul,abs_of_nonneg H.1];rw [←sq_abs g];ring)
  norm_num at E;simpa only [abs_mul] using E
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.K0_bound
#print axioms AdS5CFT4.Perturbative.BES.Cusp.K1_small
