import AdS5CFT4.Gauge.RNScalarThresholdYoung
import AdS5CFT4.Gauge.RNScalarThresholdPhysical
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! The normalized minimizing sequence at the physical strict-positive
T threshold cannot concentrate at either singular endpoint. The
sharp weighted Cauchy bound follows by optimizing the independent
Young inequality, giving logarithms rather than inverse powers.
This module establishes actual tightness/local modulus estimates;
it does not assume an attained eigenvector. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Set Filter MeasureTheory AdS5CFT4.Gauge.RNScalar
open scoped Interval Topology

theorem logOdds_mono_between {a b:ℝ}(a0:0<a)(ab:a≤b)(b1:b<1):
    0≤logOdds b-logOdds a:=by
  rw [←logOdds_integral a0 ab b1]
  apply intervalIntegral.integral_nonneg ab
  intro x hx
  exact one_div_nonneg.mpr (mul_nonneg (a0.trans_le hx.1).le (sub_nonneg.mpr (hx.2.trans_lt b1).le))

theorem squared_increment(t:Trial){K a b:ℝ}(Kp:0<K)(bound:kineticRatio t≤K)
    (a0:0<a)(ab:a≤b)(b1:b<1):
    (normalizedY t b-normalizedY t a)^2≤K*(logOdds b-logOdds a):=by
  let d:=|normalizedY t b-normalizedY t a|
  have d0:0≤d:=abs_nonneg _
  have d2:d^2=(normalizedY t b-normalizedY t a)^2:=sq_abs _
  by_cases E:d=0
  · rw [←d2,E,zero_pow (by norm_num:2≠0)]
    exact mul_nonneg Kp.le (logOdds_mono_between a0 ab b1)
  have dp:0<d:=lt_of_le_of_ne d0 (Ne.symm E)
  have hp:0<d/K:=div_pos dp Kp
  have B:=scaled_increment_bound t a0 ab b1 hp
  change 2*d≤(d/K)*kineticRatio t+(logOdds b-logOdds a)/(d/K) at B
  have M:=mul_le_mul_of_nonneg_left bound hp.le
  rw [div_mul_cancel₀ _ Kp.ne'] at M
  have U:2*d≤d+(logOdds b-logOdds a)/(d/K):=B.trans (add_le_add_right M _)
  have V: d≤(logOdds b-logOdds a)/(d/K):=by linarith
  have X: d*(d/K)≤logOdds b-logOdds a:=(le_div_iff₀ hp).mp V
  have Y:=mul_le_mul_of_nonneg_right X Kp.le
  rw [←mul_assoc,div_mul_cancel₀ _ Kp.ne'] at Y
  rw [←d2,pow_two,mul_comm K]
  exact Y

theorem logOdds_lipschitz_on {δ a b:ℝ}(dp:0<δ)
    (ha:δ≤a)(ab:a≤b)(hb:b≤1-δ):
    logOdds b-logOdds a≤(b-a)/δ^2:=by
  have a0:=dp.trans_le ha
  have b1:b<1:=by linarith
  rw [←logOdds_integral a0 ab b1]
  have C:ContinuousOn (fun x:ℝ=>1/(x*(1-x))) (Icc a b):=
    continuousOn_const.div (continuous_id.continuousOn.mul (continuousOn_const.sub continuous_id.continuousOn))
      (fun x hx=>mul_ne_zero (a0.trans_le hx.1).ne' (sub_pos.mpr (hx.2.trans_lt b1)).ne')
  have I:IntervalIntegrable (fun x:ℝ=>1/(x*(1-x))) volume a b:=by
    rw [←uIcc_of_le ab] at C;exact C.intervalIntegrable
  have M:=intervalIntegral.integral_mono_on ab I (continuous_const.intervalIntegrable a b)
    (fun x hx=>by
      have H:δ≤1-x:=by linarith [hx.2]
      have U:δ^2≤x*(1-x):=by
        rw [pow_two]
        exact mul_le_mul (ha.trans hx.1) H dp.le (a0.trans_le hx.1).le
      exact one_div_le_one_div_of_le (sq_pos_of_pos dp) U)
  rw [intervalIntegral.integral_const] at M
  simpa only [smul_eq_mul,mul_one_div] using M

theorem local_modulus(t:Trial){K δ a b:ℝ}(Kp:0<K)(bound:kineticRatio t≤K)(dp:0<δ)
    (ha:δ≤a)(ab:a≤b)(hb:b≤1-δ):
    (normalizedY t b-normalizedY t a)^2≤K*(b-a)/δ^2:=by
  have A:=squared_increment t Kp bound (dp.trans_le ha) ab (show b<1 by linarith)
  have B:=mul_le_mul_of_nonneg_left (logOdds_lipschitz_on dp ha ab hb) Kp.le
  simpa only [mul_div_assoc] using A.trans B

theorem anchor_logOdds {a:ℝ}(ha:a∈Icc (1/4:ℝ) (3/4)):
    |logOdds a|≤6:=by
  have a0:0<a:=by linarith [ha.1]
  have a1:a<1:=by linarith [ha.2]
  have c0:0<1-a:=by linarith
  have A:log a≤0:=log_nonpos a0.le a1.le
  have B:log (1-a)≤0:=log_nonpos c0.le (by linarith)
  have C:=log_le_sub_one_of_pos (inv_pos.mpr a0)
  have D:=log_le_sub_one_of_pos (inv_pos.mpr c0)
  rw [log_inv] at C D
  have U:a⁻¹≤4:=by
    change 1/a≤4
    have H:=one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1/4) ha.1
    norm_num at H;exact H
  have V:(1-a)⁻¹≤4:=by
    change 1/(1-a)≤4
    have H:=one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1/4) (show 1/4≤1-a by linarith [ha.2])
    norm_num at H;exact H
  unfold logOdds
  have H:=abs_add_le (log a) (-log (1-a))
  rw [←sub_eq_add_neg,abs_neg,abs_of_nonpos A,abs_of_nonpos B] at H
  linarith

def majorant (K x:ℝ):ℝ:=32+2*K*(6+|log x|+|log (1-x)|)

theorem pointwise_majorant (t:Trial){K x:ℝ}(Kp:0<K)(bound:kineticRatio t≤K)(hx:x∈Ioo (0:ℝ) 1):
    (normalizedY t x)^2≤majorant K x:=by
  obtain ⟨a,ha,H⟩:=normalized_anchor t
  have a0:0<a:=by linarith [ha.1]
  have a1:a<1:=by linarith [ha.2]
  have A:=anchor_logOdds ha
  have B:|logOdds x-logOdds a|≤6+|log x|+|log (1-x)|:=by
    have J:=abs_sub_le (logOdds x) (0:ℝ) (logOdds a)
    simp only [sub_zero,zero_sub,abs_neg] at J
    have Q:|logOdds x|≤|log x|+|log (1-x)|:=by
      unfold logOdds
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (log x) (-log (1-x))
    linarith
  have D:(normalizedY t x-normalizedY t a)^2≤K*|logOdds x-logOdds a|:=by
    rcases le_total a x with h|h
    · have R:=squared_increment t Kp bound a0 h hx.2
      exact R.trans (mul_le_mul_of_nonneg_left (le_abs_self _) Kp.le)
    · have R:=squared_increment t Kp bound hx.1 h a1
      have M:=mul_le_mul_of_nonneg_left (le_abs_self (logOdds a-logOdds x)) Kp.le
      rw [abs_sub_comm] at M
      nlinarith [R,M]
  have J:=mul_le_mul_of_nonneg_left B Kp.le
  unfold majorant
  nlinarith [sq_nonneg (normalizedY t x-2*normalizedY t a),H,D,J]

theorem majorant_integrable(K a b:ℝ):IntervalIntegrable (majorant K) volume a b:=by
  have A:IntervalIntegrable (fun x:ℝ=>|log x|) volume a b:=(intervalIntegrable_log' (a:=a) (b:=b)).abs
  have B0:IntervalIntegrable log volume (1-a) (1-b):=intervalIntegrable_log'
  have B:IntervalIntegrable (fun x:ℝ=>|log (1-x)|) volume a b:=by
    have I:=(B0.comp_sub_left 1).abs
    simpa only [sub_sub_cancel] using I
  have C:IntervalIntegrable (fun _:ℝ=>(6:ℝ)) volume a b:=continuous_const.intervalIntegrable _ _
  have D:IntervalIntegrable (fun _:ℝ=>(32:ℝ)) volume a b:=continuous_const.intervalIntegrable _ _
  exact D.add (((C.add A).add B).const_mul (2*K))

def tailBound(K δ:ℝ):ℝ:=(∫x in (0:ℝ)..δ,majorant K x)+(∫x in 1-δ..1,majorant K x)
theorem tail_limit(K:ℝ):Tendsto (tailBound K) (𝓝 (0:ℝ)) (𝓝 0):=by
  let P:=fun b:ℝ=>∫x in (0:ℝ)..b,majorant K x
  have C:Continuous P:=continuous_primitive (majorant_integrable K) 0
  have E(d:ℝ):tailBound K d=P d+P 1-P (1-d):=by
    have I:=intervalIntegral.integral_add_adjacent_intervals (majorant_integrable K 0 (1-d))
      (majorant_integrable K (1-d) 1)
    change P (1-d)+_=P 1 at I
    unfold tailBound
    change P d+_ =_
    linarith
  have D:Continuous (tailBound K):=by
    rw [show tailBound K=(fun d=>P d+P 1-P (1-d)) from funext E]
    exact (C.add continuous_const).sub (C.comp (continuous_const.sub continuous_id))
  have Z:tailBound K 0=0:=by unfold tailBound;simp
  exact Z ▸ D.continuousAt.tendsto

theorem actual_endpoint_tightness(t:Trial){K δ:ℝ}(Kp:0<K)(bound:kineticRatio t≤K)
    (dp:0<δ)(d1:δ<1):
    (∫x in (0:ℝ)..δ,x*(normalizedY t x)^2)+(∫x in 1-δ..1,x*(normalizedY t x)^2)≤tailBound K δ:=by
  have C:Continuous (fun x:ℝ=>x*(normalizedY t x)^2):=continuous_id.mul ((normalizedY_cont t).pow 2)
  have F(x:ℝ)(hx:x∈Ioo (0:ℝ) 1):x*(normalizedY t x)^2≤majorant K x:=by
    have A:=mul_le_mul_of_nonneg_right hx.2.le (sq_nonneg (normalizedY t x))
    rw [one_mul] at A
    exact A.trans (pointwise_majorant t Kp bound hx)
  have A:=intervalIntegral.integral_mono_on_of_le_Ioo dp.le (C.intervalIntegrable 0 δ)
    (majorant_integrable K 0 δ) (fun x hx=>F x ⟨hx.1,hx.2.trans d1⟩)
  have B:=intervalIntegral.integral_mono_on_of_le_Ioo (show 1-δ≤1 by linarith) (C.intervalIntegrable (1-δ) 1)
    (majorant_integrable K (1-δ) 1) (fun x hx=>F x ⟨(sub_pos.mpr d1).trans hx.1,hx.2⟩)
  exact add_le_add A B

theorem actual_minimizing_sequence {ec:ℝ}(ec0:0≤ec)(ec2:ec<2)(Z:bottom ec=0):
    ∃s:ℕ→Trial,∀n:ℕ,0≤rayleigh ec (s n) ∧ rayleigh ec (s n)<1/(n+1:ℝ) ∧
      kineticRatio (s n)≤(1+2*boundConstant ec)/gap ec:=by
  have H:=at_threshold_approximation ec0 ec2 Z
  have Q(n:ℕ):∃t:Trial,0≤rayleigh ec t ∧ rayleigh ec t<1/(n+1:ℝ):=
    H.2 _ (by positivity)
  choose s hs using Q
  refine ⟨s,fun n=>⟨(hs n).1,(hs n).2,?_⟩⟩
  have A:=trial_lower ec0 le_rfl ec2 (s n)
  have B:1/(n+1:ℝ)≤1:=(div_le_one (by positivity)).mpr (by positivity)
  have G:0<gap ec:=by unfold gap;linarith
  exact (le_div_iff₀ G).mpr (by nlinarith [(hs n).2,A,B])

#print axioms squared_increment
#print axioms local_modulus
#print axioms pointwise_majorant
#print axioms actual_minimizing_sequence
#print axioms actual_endpoint_tightness
#print axioms tail_limit
end AdS5CFT4.Gauge.RNScalar.Threshold
