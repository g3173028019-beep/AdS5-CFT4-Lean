import AdS5CFT4.Localization.MassKernel
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Radial parameter period of the one-loop scalar box
The sum-integral interchange is absolute on the entire open unit square,
including the coincident upper-corner singularity. -/
open MeasureTheory Real Set Filter
noncomputable section
namespace AdS5CFT4.Localization.BoxRadial
open MassKernel

abbrev μ : Measure ℝ := volume.restrict (Ioo 0 1)
abbrev μ2 : Measure (ℝ×ℝ) := μ.prod μ
def powF (n : ℕ) (r : ℝ) := r^n
def logF (n : ℕ) (r : ℝ) := r^n*(-log r)

theorem int_pow (n : ℕ) : Integrable (powF n) μ := by
  rw [μ,restrict_Ioo_eq_restrict_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ((continuous_id.pow n).intervalIntegrable 0 1)
theorem int_log (n : ℕ) : Integrable (logF n) μ := by
  rw [μ,restrict_Ioo_eq_restrict_Ioc]
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
  exact (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).neg.continuousOn_mul (continuous_id.pow n).continuousOn

theorem pow_value (n : ℕ) : ∫ r,powF n r ∂μ=1/((n:ℝ)+1) := by
  rw [μ,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  simp [powF,integral_pow]

theorem log_value (n : ℕ) : ∫ r,logF n r ∂μ=1/((n:ℝ)+1)^2 := by
  have H := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a:=0) (b:=1)
    (f:=fun x : ℝ ↦x^(n+1)) (f':=fun x ↦((n:ℝ)+1)*x^n) (g:=Real.log)
    ((continuous_id.pow _).continuousOn)
    (fun x _ ↦by simpa only [Nat.cast_add,Nat.cast_one,Nat.succ_sub_one] using hasDerivAt_pow (n+1) x)
    (fun x hx ↦by
      have h : 0<x := by simpa using hx.1
      positivity)
  simp only [zero_pow (Nat.succ_ne_zero _),one_pow,integral_log,Real.log_zero,Real.log_one] at H
  have E (x : ℝ) : (Real.log ∘ fun t : ℝ ↦t^(n+1)) x*(((n:ℝ)+1)*x^n)= -((n:ℝ)+1)^2*logF n x := by
    unfold logF;rw [Function.comp_apply,Real.log_pow];push_cast;ring
  simp_rw [E,intervalIntegral.integral_const_mul] at H
  rw [μ,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have P : 0<(n:ℝ)+1 := by positivity
  field_simp;linarith only [H]

def mode (n : ℕ) (u : ℝ×ℝ) := logF (2*n+1) u.1*powF n u.2+powF (2*n+1) u.1*logF n u.2
def radial (u : ℝ×ℝ) := u.1*(-log u.1-log u.2)/(1-u.1^2*u.2)
theorem mode_integrable (n : ℕ) : Integrable (mode n) μ2 :=
  ((int_log (2*n+1)).mul_prod (int_pow n)).add ((int_pow (2*n+1)).mul_prod (int_log n))
theorem mode_value (n : ℕ) : ∫ u,mode n u ∂μ2=(3/4)*(1/p n^3) := by
  rw [show mode n=fun u : ℝ×ℝ ↦logF (2*n+1) u.1*powF n u.2+powF (2*n+1) u.1*logF n u.2 from rfl,
    integral_add ((int_log (2*n+1)).mul_prod (int_pow n)) ((int_pow (2*n+1)).mul_prod (int_log n)),
    integral_prod_mul,integral_prod_mul,pow_value,pow_value,log_value,log_value]
  unfold p;push_cast
  have P : 0<(n:ℝ)+1 := by positivity
  field_simp;ring

theorem square_ae : ∀ᵐ u ∂μ2,u.1∈Ioo (0:ℝ) 1 ∧ u.2∈Ioo (0:ℝ) 1 := by
  have h : ∀ᵐ r ∂μ,r∈Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

theorem mode_sum (u : ℝ×ℝ) (a : u.1∈Ioo (0:ℝ) 1) (b : u.2∈Ioo (0:ℝ) 1) :
    HasSum (fun n ↦mode n u) (radial u) := by
  have P := mul_pos (sq_pos_of_pos a.1) b.1
  have Q : u.1^2*u.2<1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr b.2.le) (sq_nonneg u.1),mul_pos (sub_pos.mpr a.2) (add_pos a.1 zero_lt_one)]
  have H := (hasSum_geometric_of_lt_one P.le Q).mul_left (u.1*(-log u.1-log u.2))
  rw [radial,div_eq_mul_inv]
  apply H.congr_fun;intro n
  unfold mode logF powF;rw [mul_pow,pow_add,pow_mul];ring

theorem integral_radial : ∫ u,radial u ∂μ2=3/4*moment 3 := by
  have M := (sum_moment (by decide : 1<3)).mul_left (3/4:ℝ)
  have H (n : ℕ) : ∫ u,‖mode n u‖ ∂μ2=(3/4)*(1/p n^3) := by
    rw [←mode_value]
    apply integral_congr_ae
    filter_upwards [square_ae] with u hu
    rw [norm_eq_abs,abs_of_nonneg]
    have A := log_neg hu.1.1 hu.1.2
    have B := log_neg hu.2.1 hu.2.2
    have R := hu.1.1;have T := hu.2.1
    have Z := neg_nonneg.mpr A.le;have Y := neg_nonneg.mpr B.le
    unfold mode powF logF;positivity
  have I := hasSum_integral_of_summable_integral_norm mode_integrable (M.congr (fun n ↦(H n).symm))
  rw [←integral_congr_ae (f:=fun u ↦ ∑' n,mode n u) (g:=radial)
    (square_ae.mono (fun u h ↦(mode_sum u h.1 h.2).tsum_eq)),←I.tsum_eq]
  simp_rw [mode_value,tsum_mul_left];rfl
#print axioms integral_radial
end AdS5CFT4.Localization.BoxRadial
