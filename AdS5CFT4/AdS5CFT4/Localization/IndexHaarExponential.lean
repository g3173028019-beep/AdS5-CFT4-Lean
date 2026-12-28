import AdS5CFT4.Localization.IndexHaarRealMoment
import AdS5CFT4.Localization.IndexHaarFiniteSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-! Actual finite-winding confined matrix integral, not a formal
moment-generating series. Use the measured arbitrary-rank norm bound
before exchanging either integral with summation or rank with summation. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset MeasureTheory Filter SchurGas
open scoped Topology

noncomputable def expCoefficient {K:ℕ} (c:Fin K→ℝ) (m:Fin K→ℕ) : ℝ :=
  ∏i:Fin K,(c i/((i.val+1:ℕ):ℝ))^(m i)/((m i).factorial:ℝ)

noncomputable def expTerm {K N:ℕ} (c:Fin K→ℝ) (m:Fin K→ℕ) (x:Fin N→ℝ) : ℝ :=
  expCoefficient c m*momentIntegrand m x

noncomputable def finiteIndex (N:ℕ) {K:ℕ} (c:Fin K→ℝ) : ℝ :=
  ∫x,realDensity x*Real.exp (∑i:Fin K,c i*traceSquare i.val x/((i.val+1:ℕ):ℝ)) ∂angles N

theorem expCoefficient_cancel {K:ℕ} (c:Fin K→ℝ) (m:Fin K→ℕ) :
    expCoefficient c m*factorialWeight m=∏i:Fin K,(c i)^(m i) := by
  unfold expCoefficient factorialWeight
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hn : ((i.val+1:ℕ):ℝ)≠0 := by positivity
  have hf : ((m i).factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (m i)
  rw [div_pow]
  field_simp

theorem abs_cancel {K:ℕ} (c:Fin K→ℝ) (m:Fin K→ℕ) :
    |expCoefficient c m| *factorialWeight m=∏i:Fin K,|c i|^(m i) := by
  have H := expCoefficient_cancel (fun i=>|c i|) m
  rw [←H]
  congr 1
  unfold expCoefficient
  rw [Finset.abs_prod]
  apply prod_congr rfl
  intro i _
  simp [abs_div,abs_pow,abs_of_nonneg (show (0:ℝ)≤((i.val:ℕ):ℝ)+1 by positivity),
    abs_of_nonneg (show (0:ℝ)≤((m i).factorial:ℝ) by positivity)]

theorem expTerm_sum {K N:ℕ} (c:Fin K→ℝ) (x:Fin N→ℝ) :
    HasSum (fun m:Fin K→ℕ=>expTerm c m x)
      (realDensity x*Real.exp (∑i:Fin K,c i*traceSquare i.val x/((i.val+1:ℕ):ℝ))) := by
  have H:= (exponential_multi K (fun i=>c i*traceSquare i.val x/((i.val+1:ℕ):ℝ))).mul_left (realDensity x)
  convert H using 1
  ext m
  unfold expTerm expCoefficient momentIntegrand
  rw [mul_left_comm,←prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [mul_comm (c i),mul_div_assoc,mul_pow]
  ring

theorem expTerm_integrable {K N:ℕ} (c:Fin K→ℝ) (m:Fin K→ℕ) :
    Integrable (expTerm c m) (angles N) :=
  (moment_integrable (N:=N) m).const_mul _

theorem expTerm_integral (N:ℕ) {K:ℕ} (c:Fin K→ℝ) (m:Fin K→ℕ) :
    (∫x,expTerm c m x ∂angles N)=expCoefficient c m*realMoment N m := by
  unfold expTerm realMoment; exact integral_const_mul _ _

theorem expTerm_integral_abs (N:ℕ) {K:ℕ} (c:Fin K→ℝ) (m:Fin K→ℕ) :
    (∫x,‖expTerm c m x‖ ∂angles N)=|expCoefficient c m| *realMoment N m := by
  unfold expTerm realMoment
  simp_rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (moment_nonneg m _),integral_const_mul]

theorem expTerm_major (N:ℕ) {K:ℕ} (c:Fin K→ℝ) (m:Fin K→ℕ) :
    (∫x,‖expTerm c m x‖ ∂angles N)≤∏i:Fin K,|c i|^(m i) := by
  rw [expTerm_integral_abs,←abs_cancel]
  exact mul_le_mul_of_nonneg_left (realMoment_upper N m) (abs_nonneg _)

theorem actual_index_series (N:ℕ) {K:ℕ} (c:Fin K→ℝ) (hc:∀i,|c i|<1) :
    finiteIndex N c=∑'m:Fin K→ℕ,expCoefficient c m*realMoment N m := by
  have S := (geometric_multi K (fun i=>|c i|) (fun i=>by simpa using hc i)).summable
  have B : Summable (fun m:Fin K→ℕ=>∫x,‖expTerm c m x‖ ∂angles N) :=
    Summable.of_nonneg_of_le (fun m=>integral_nonneg (fun _=>norm_nonneg _))
      (expTerm_major N c) S
  unfold finiteIndex
  simp_rw [←(expTerm_sum c _).tsum_eq]
  rw [←integral_tsum_of_summable_integral_norm (fun m=>expTerm_integrable (N:=N) c m) B]
  simp_rw [expTerm_integral]

theorem finite_index_limit {K:ℕ} (c:Fin K→ℝ) (hc:∀i,|c i|<1) :
    Tendsto (fun N:ℕ=>finiteIndex N c) atTop (𝓝 (∏i:Fin K,(1-c i)⁻¹)) := by
  simp_rw [actual_index_series _ c hc]
  rw [←(geometric_multi K c hc).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence
    ((geometric_multi K (fun i=>|c i|) (fun i=>by simpa using hc i)).summable)
  · intro m
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (multiWord K m).sum] with N hN
    rw [realMoment_stable N m hN,expCoefficient_cancel]
  · exact Eventually.of_forall (fun N m=>by
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (realMoment_nonneg N m),←abs_cancel]
      exact mul_le_mul_of_nonneg_left (realMoment_upper N m) (abs_nonneg _))

#print axioms actual_index_series
#print axioms finite_index_limit
end AdS5CFT4.Localization.IndexHaarStable
