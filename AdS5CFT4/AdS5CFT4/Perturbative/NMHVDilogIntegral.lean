import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Real dilogarithm interval period.
The Euclidean one-loop ratio uses Li₂(1-u). Define the actual real
logarithmic parameter integral, prove its absolutely convergent
positive series on the entire closed physical [0,1] argument range
including endpoints. The logarithmic endpoint is not discarded by
the total Bochner integral convention. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NMHV.Dilog
open Real Set MeasureTheory Filter
open scoped Interval Topology
def kernel (t:ℝ):ℝ:=-log (1-t)/t
def D (x:ℝ):ℝ:=∫t in 0..x,kernel t
def k (n:ℕ):ℝ:=n+1
def mode (n:ℕ) (t:ℝ):ℝ:=t^n/k n
def moment (x:ℝ) (n:ℕ):ℝ:=x^(n+1)/(k n)^2
theorem k_pos (n:ℕ):0<k n:=by unfold k;positivity
theorem basel:HasSum (fun n=>1/(k n)^2) (π^2/6):=by
  simpa [k] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
theorem mode_cont (n:ℕ):Continuous (mode n):=by unfold mode;fun_prop
theorem integral_mode {x:ℝ} (X:0≤x) (n:ℕ):
    (∫t in Ioo 0 x,mode n t)=moment x n:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le X]
  unfold mode moment
  rw [intervalIntegral.integral_div,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,k]
  rw [div_div,pow_two]
theorem mode_integrable {x:ℝ} (X:0≤x) (n:ℕ):IntegrableOn (mode n) (Ioo 0 x):=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le X).mp ((mode_cont n).intervalIntegrable 0 x)
theorem moment_summable {x:ℝ} (A:0≤x) (B:x≤1):Summable (moment x):=by
  apply Summable.of_nonneg_of_le (fun n=>by unfold moment;positivity) _ basel.summable
  intro n
  unfold moment
  exact div_le_div_of_nonneg_right (pow_le_one₀ A B) (sq_nonneg _)
theorem integral_mode_norm {x:ℝ} (X:0≤x) (n:ℕ):
    (∫t in Ioo 0 x,‖mode n t‖)=moment x n:=by
  rw [←integral_mode X n]
  exact setIntegral_congr_fun measurableSet_Ioo (fun t T=>Real.norm_of_nonneg
    (div_nonneg (pow_nonneg T.1.le _) (k_pos n).le))
theorem kernel_modes {t:ℝ} (T:0<t) (U:t<1):HasSum (fun n=>mode n t) (kernel t):=by
  have H:|t|<1:=by rw [abs_of_pos T];exact U
  have E:=(Real.hasSum_pow_div_log_of_abs_lt_one H).mul_left t⁻¹
  have F:(fun n:ℕ=>t⁻¹*(t^(n+1)/(n+1)))=(fun n=>mode n t):=by
    funext n
    unfold mode k
    rw [pow_succ]
    field_simp [T.ne']
  rw [F] at E
  simpa [kernel,div_eq_mul_inv,mul_comm] using E
theorem D_series {x:ℝ} (A:0≤x) (B:x≤1):
    D x=∑'n,moment x n:=by
  unfold D
  rw [intervalIntegral.integral_of_le A,integral_Ioc_eq_integral_Ioo]
  calc
    _=∫t in Ioo 0 x,∑'n,mode n t:=
      setIntegral_congr_fun measurableSet_Ioo
        (fun t T=>(kernel_modes T.1 (T.2.trans_le B)).tsum_eq.symm)
    _=∑'n,∫t in Ioo 0 x,mode n t:=
      (integral_tsum_of_summable_integral_norm (mode_integrable A)
        (by simpa only [integral_mode_norm A] using moment_summable A B)).symm
    _=_:=by simp only [integral_mode A]
theorem D_zero:D 0=0:=by simp [D]
theorem D_one:D 1=π^2/6:=by
  rw [D_series (by norm_num) (by norm_num)]
  simpa only [moment,one_pow] using basel.tsum_eq
theorem kernel_intervalIntegrable:IntervalIntegrable kernel volume 0 1:=by
  by_contra H
  have E:D 1=0:=by unfold D;exact intervalIntegral.integral_undef H
  rw [D_one] at E
  exact (by positivity : (0:ℝ)<π^2/6).ne' E
theorem kernel_measurable:Measurable kernel:=by unfold kernel;fun_prop
theorem kernel_contAt {x:ℝ} (A:0<x) (B:x<1):ContinuousAt kernel x:=by
  unfold kernel
  exact (((continuous_const.sub continuous_id).continuousAt.log (sub_ne_zero.mpr B.ne')).neg).div
    continuous_id.continuousAt A.ne'
theorem D_deriv {x:ℝ} (A:0<x) (B:x<1):HasDerivAt D (kernel x) x:=by
  unfold D
  apply intervalIntegral.integral_hasDerivAt_right
  · exact kernel_intervalIntegrable.mono_set (by rw [uIcc_of_le A.le,uIcc_of_le (by norm_num:0≤(1:ℝ))];exact Icc_subset_Icc_right B.le)
  · exact kernel_measurable.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact kernel_contAt A B
theorem D_cont:ContinuousOn D (Icc 0 1):=by
  unfold D
  simpa only [uIcc_of_le (by norm_num:0≤(1:ℝ))] using
    (intervalIntegral.continuousOn_primitive_interval' kernel_intervalIntegrable (left_mem_uIcc: (0:ℝ)∈uIcc 0 1))
end AdS5CFT4.Perturbative.NMHV.Dilog
#print axioms AdS5CFT4.Perturbative.NMHV.Dilog.D_series
#print axioms AdS5CFT4.Perturbative.NMHV.Dilog.D_one
#print axioms AdS5CFT4.Perturbative.NMHV.Dilog.D_deriv
