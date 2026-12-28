import AdS5CFT4.Localization.BoxParameter
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Principal holomorphic primitive of the Euclidean one-loop box
Integrating the real logarithmic parameter modes, not a formal Taylor
ansatz, produces the usual Li₂ and log(1-z) on the open unit disk.
At separated complex-conjugate roots their antisymmetrization is single
valued. The finite-r radial integrability estimate does not assume a
uniform bound as the roots approach one.
-/
open MeasureTheory Set Real
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.SUSY.BoxPoly
open Localization.BoxRadial

def w (r:ℝ) (n:ℕ) (t:ℝ) := (-log r)*powF n t+logF n t
def value (r:ℝ) (n:ℕ) := (-log r)/((n:ℝ)+1)+1/((n:ℝ)+1)^2
def cwave (r:ℝ) (z:ℂ) (n:ℕ) (t:ℝ) := z^(n+1)*(w r n t:ℂ)
def kernel (r:ℝ) (z:ℂ) (t:ℝ) := z/(1-z*t)*((-log r-log t:ℝ):ℂ)
def Li₂ (z:ℂ) := ∑' n:ℕ, z^(n+1)/((n:ℂ)+1)^2
def primitive (r:ℝ) (z:ℂ) := Li₂ z+(log r:ℂ)*Complex.log (1-z)

theorem wi (r:ℝ) (n:ℕ) : Integrable (w r n) μ := ((int_pow n).const_mul (-log r)).add (int_log n)
theorem wv (r:ℝ) (n:ℕ) : ∫ t,w r n t ∂μ=value r n := by
  simp only [w,integral_add ((int_pow n).const_mul _) (int_log n),integral_const_mul,pow_value,log_value,value];ring
theorem cwi (r:ℝ) (z:ℂ) (n:ℕ) : Integrable (cwave r z n) μ := (wi r n).ofReal.const_mul _
theorem cv (r:ℝ) (z:ℂ) (n:ℕ) : ∫ t,cwave r z n t ∂μ=z^(n+1)*value r n := by
  have O : (∫ t,(w r n t:ℂ) ∂μ) = Complex.ofReal (∫ t,w r n t ∂μ) := integral_ofReal
  simp only [cwave,integral_const_mul,O,wv]
theorem vn {r:ℝ} (r0:0<r) (r1:r<1) (n:ℕ) : 0≤value r n ∧ value r n≤1-log r := by
  have P:1≤(n:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have L:0≤ -log r := neg_nonneg.mpr (log_neg r0 r1).le
  constructor
  · unfold value;positivity
  · have A : -log r/((n:ℝ)+1)≤ -log r := div_le_self L P
    have B : 1/((n:ℝ)+1)^2≤1 := div_le_self zero_le_one (one_le_pow₀ P)
    unfold value;linarith

theorem measured_norm {r:ℝ} (r0:0<r) (r1:r<1) (z:ℂ) (n:ℕ) :
    ∫ t,‖cwave r z n t‖ ∂μ = ‖z‖^(n+1)*value r n := by
  rw [←wv,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
  have R:0≤ -log r := neg_nonneg.mpr (log_neg r0 r1).le
  have T:0≤ -log t := neg_nonneg.mpr (log_neg ht.1 ht.2).le
  have ht0:=ht.1
  have W:0≤w r n t := by unfold w powF logF;positivity
  simp [cwave,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg W]

theorem geom {r:ℝ} {z:ℂ} (hz:‖z‖<1) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1) :
    HasSum (fun n↦cwave r z n t) (kernel r z t) := by
  have M:‖z*(t:ℂ)‖<1 := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1];exact (mul_lt_mul_of_pos_right hz ht.1).trans_le (by simpa using ht.2.le)
  have H:=((hasSum_geometric_of_norm_lt_one M).mul_left z).mul_right ((-log r-log t:ℝ):ℂ)
  convert H using 1
  · funext n
    simp only [cwave,w,logF,powF,mul_pow,pow_succ,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  · unfold kernel;ring

theorem integral_kernel {r:ℝ} (r0:0<r) (r1:r<1) {z:ℂ} (hz:‖z‖<1) :
    ∫ t,kernel r z t ∂μ = primitive r z := by
  have M:Summable (fun n↦∫ t,‖cwave r z n t‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _↦integral_nonneg (fun _↦norm_nonneg _)) _
      (((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right ‖z‖).mul_right (1-log r))
    intro n;rw [measured_norm r0 r1,pow_succ]
    exact mul_le_mul_of_nonneg_left (vn r0 r1 n).2 (by positivity)
  have S:=hasSum_integral_of_summable_integral_norm (cwi r z) M
  have eqv : (∫ t,∑' n,cwave r z n t ∂μ)=∫ t,kernel r z t ∂μ :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono (fun _ ht↦(geom hz ht).tsum_eq))
  rw [eqv] at S
  simp_rw [cv] at S
  have logsum:=(Complex.hasSum_taylorSeries_neg_log' hz).mul_left ((-log r:ℝ):ℂ)
  have split:=S.sub logsum
  have coeff (n:ℕ) : z^(n+1)*(value r n:ℂ) - ((-log r:ℝ):ℂ)*(z^(n+1)/((n:ℂ)+1)) =
      z^(n+1)/((n:ℂ)+1)^2 := by unfold value;push_cast;ring
  simp only [coeff] at split
  have L:Li₂ z = (∫ t,kernel r z t ∂μ)-((-log r:ℝ):ℂ)*(-Complex.log (1-z)) := split.tsum_eq
  unfold primitive;rw [L];push_cast;ring

#print axioms integral_kernel
end AdS5CFT4.SUSY.BoxPoly
