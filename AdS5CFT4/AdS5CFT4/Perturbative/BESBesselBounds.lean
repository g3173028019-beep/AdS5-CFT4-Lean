import AdS5CFT4.Perturbative.BESRealBessel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Uniform real-axis Bessel kernel remainder estimates.
All angular weights are nonnegative and their exact periods are finite.
Global cosine Taylor bounds, rather than a small-gt expansion integrated
over an unbounded t interval, give the uniform estimates needed for the
BES weak expansion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
def angWeight (n:ℕ) (θ:ℝ):ℝ:=sin θ^(2*n)
def mass (n:ℕ):ℝ:=∫θ in (0:ℝ)..π,angWeight n θ
def cosMoment (n:ℕ):ℝ:=∫θ in (0:ℝ)..π,angWeight n θ*cos θ^2
theorem weight_nonneg (n:ℕ) (t:ℝ):0≤angWeight n t:=by unfold angWeight;rw [pow_mul];positivity
theorem mass_nonneg (n:ℕ):0≤mass n:=intervalIntegral.integral_nonneg_of_forall pi_pos.le (weight_nonneg n)
theorem angular_abs (n:ℕ) (f:ℝ→ℝ) (F:Continuous f) (K:ℝ) (H:∀t,|f t|≤K):
    |∫t in (0:ℝ)..π,angWeight n t*f t|≤K*mass n:=by
  calc _≤∫t in (0:ℝ)..π,|angWeight n t*f t|:=intervalIntegral.abs_integral_le_integral_abs pi_pos.le
       _≤∫t in (0:ℝ)..π,K*angWeight n t:=by
         apply intervalIntegral.integral_mono_on pi_pos.le
         · exact ((show Continuous (fun t=>angWeight n t*f t) by unfold angWeight;fun_prop).abs).intervalIntegrable _ _
         · exact (show Continuous (fun t=>K*angWeight n t) by unfold angWeight;fun_prop).intervalIntegrable _ _
         · intro t _;rw [abs_mul,abs_of_nonneg (weight_nonneg n t),mul_comm K];exact mul_le_mul_of_nonneg_left (H t) (weight_nonneg n t)
       _=_:=by rw [intervalIntegral.integral_const_mul,mass]
theorem raw_bound (n:ℕ) (x:ℝ):|rawJ n x|≤mass n:=by
  simpa [rawJ,angWeight] using angular_abs n (fun t=>cos (2*x*cos t)) (by fun_prop) 1 (fun t=>abs_cos_le_one _)
theorem mass_read1:mass 1=π/2:=by simpa [mass,angWeight] using sin2_period
theorem mass_read2:mass 2=3*π/8:=by simpa [mass,angWeight] using sin4_period
theorem mass_read3:mass 3=5*π/16:=by simpa [mass,angWeight] using sin6_period
theorem cosMoment_eval (n:ℕ):cosMoment n=mass n-mass (n+1):=by
  unfold cosMoment mass angWeight
  rw [←intervalIntegral.integral_sub ((show Continuous (fun t=>sin t^(2*n)) by fun_prop).intervalIntegrable _ _) ((show Continuous (fun t=>sin t^(2*(n+1))) by fun_prop).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr;intro t _
  dsimp only
  have C:cos t^2=1-sin t^2:=by linarith [sin_sq_add_cos_sq t]
  rw [show 2*(n+1)=2*n+2 by omega,pow_add,C];ring
theorem cosMoment_read1:cosMoment 1=π/8:=by rw [cosMoment_eval,mass_read1,mass_read2];ring
theorem cosMoment_read2:cosMoment 2=π/16:=by rw [cosMoment_eval,mass_read2,mass_read3];ring
theorem cos_deficit (x t:ℝ):|cos (2*x*cos t)-1|≤2*x^2:=by
  have E:=one_sub_sq_div_two_le_cos (x:=2*x*cos t)
  have W:=mul_le_mul_of_nonneg_left (cos_sq_le_one t) (sq_nonneg x)
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  nlinarith
theorem cos_second_error (x t:ℝ):|cos (2*x*cos t)-(1-2*x^2*cos t^2)|≤(2/3)*x^4:=by
  have A:=one_sub_sq_div_two_le_cos (x:=2*x*cos t)
  have B:=cos_le_one_sub_sq_div_two_add_pow_four (2*x*cos t)
  have C:cos t^4≤1:=by
    rw [show 4=2*2 by decide,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (cos_sq_le_one t) 2).trans (by norm_num)
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left C (show 0≤x^4 by positivity)]
theorem raw_deficit (n:ℕ) (x:ℝ):|rawJ n x-mass n|≤2*x^2*mass n:=by
  have H:=angular_abs n (fun t=>cos (2*x*cos t)-1) (by fun_prop) (2*x^2) (cos_deficit x)
  apply le_trans (le_of_eq _) H
  congr 1;unfold rawJ mass angWeight
  rw [←intervalIntegral.integral_sub
    ((show Continuous (fun t=>sin t^(2*n)*cos (2*x*cos t)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t=>sin t^(2*n)) by fun_prop).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr;intro t _;ring
theorem raw_second (n:ℕ) (x:ℝ):
    |rawJ n x-(mass n-2*x^2*cosMoment n)|≤((2/3)*x^4)*mass n:=by
  have H:=angular_abs n (fun t=>cos (2*x*cos t)-(1-2*x^2*cos t^2)) (by fun_prop) ((2/3)*x^4) (cos_second_error x)
  apply le_trans (le_of_eq _) H
  congr 1
  unfold rawJ mass cosMoment angWeight
  rw [←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub ((show Continuous (fun t=>sin t^(2*n)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t=>2*x^2*(sin t^(2*n)*cos t^2)) by fun_prop).intervalIntegrable _ _),
    ←intervalIntegral.integral_sub
      ((show Continuous (fun t=>sin t^(2*n)*cos (2*x*cos t)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t=>sin t^(2*n)-2*x^2*(sin t^(2*n)*cos t^2)) by fun_prop).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr;intro t _;ring
theorem j1_bound (x:ℝ):|j1Scaled x|≤1:=by
  have H:=mul_le_mul_of_nonneg_left (raw_bound 1 x) (show 0≤2/π by positivity)
  rw [mass_read1] at H;unfold j1Scaled;rw [abs_mul,abs_of_nonneg (by positivity)]
  convert H using 1;field_simp [pi_ne_zero] <;>ring
theorem j2_bound (x:ℝ):|j2Scaled x|≤1/2:=by
  have H:=mul_le_mul_of_nonneg_left (raw_bound 2 x) (show 0≤4/(3*π) by positivity)
  rw [mass_read2] at H;unfold j2Scaled;rw [abs_mul,abs_of_nonneg (by positivity)]
  convert H using 1;field_simp [pi_ne_zero] <;>ring
theorem j2_deficit (x:ℝ):|j2Scaled x-1/2|≤x^2:=by
  have H:=mul_le_mul_of_nonneg_left (raw_deficit 2 x) (show 0≤4/(3*π) by positivity)
  rw [mass_read2] at H
  have E:j2Scaled x-1/2=(4/(3*π))*(rawJ 2 x-3*π/8):=by unfold j2Scaled;field_simp [pi_ne_zero];ring
  rw [E,abs_mul,abs_of_nonneg (by positivity)]
  convert H using 1;field_simp [pi_ne_zero] <;>ring
theorem j1_second (x:ℝ):|j1Scaled x-(1-x^2/2)|≤(2/3)*x^4:=by
  have H:=mul_le_mul_of_nonneg_left (raw_second 1 x) (show 0≤2/π by positivity)
  rw [mass_read1,cosMoment_read1] at H
  have E:j1Scaled x-(1-x^2/2)=(2/π)*(rawJ 1 x-(π/2-2*x^2*(π/8))):=by
    unfold j1Scaled;field_simp [pi_ne_zero];ring
  rw [E,abs_mul,abs_of_nonneg (by positivity)]
  convert H using 1;field_simp [pi_ne_zero] <;>ring
theorem j2_second (x:ℝ):|j2Scaled x-(1/2-x^2/6)|≤(1/3)*x^4:=by
  have H:=mul_le_mul_of_nonneg_left (raw_second 2 x) (show 0≤4/(3*π) by positivity)
  rw [mass_read2,cosMoment_read2] at H
  have E:j2Scaled x-(1/2-x^2/6)=(4/(3*π))*(rawJ 2 x-(3*π/8-2*x^2*(π/16))):=by
    unfold j2Scaled;field_simp [pi_ne_zero];ring
  rw [E,abs_mul,abs_of_nonneg (by positivity)]
  convert H using 1;field_simp [pi_ne_zero] <;>ring
theorem continuous_raw (n:ℕ):Continuous (rawJ n):=by
  have C:Continuous (fun p:ℝ×ℝ=>sin p.2^(2*n)*cos (2*p.1*cos p.2)):=by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' C _ _
theorem continuous_j1:Continuous j1Scaled:=continuous_const.mul (continuous_raw 1)
theorem continuous_j2:Continuous j2Scaled:=continuous_const.mul (continuous_raw 2)
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.j1_second
#print axioms AdS5CFT4.Perturbative.BES.j2_second
