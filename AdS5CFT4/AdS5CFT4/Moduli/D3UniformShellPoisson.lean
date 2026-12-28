import AdS5CFT4.Moduli.D3UniformShellRayleigh
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Independent regular Bessel reference profiles for the shell.
The Poisson integral for integer order n is used directly with exact
first/second differentiated kernels and a vanishing-endpoint
integration by parts. No special-function ODE or root formula is
postulated, and no use of the asymptotically flat Jost matching. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell
open Real Set Filter MeasureTheory
open scoped Interval Topology

def pKernel (n : ℕ) (k x θ : ℝ) : ℝ := sin θ^(2*n)*cos (k*x*cos θ)
def pKernelD (n : ℕ) (k x θ : ℝ) : ℝ := -k*sin θ^(2*n)*cos θ*sin (k*x*cos θ)
def pKernelDD (n : ℕ) (k x θ : ℝ) : ℝ := -k^2*sin θ^(2*n)*cos θ^2*cos (k*x*cos θ)

def pWave (n : ℕ) (k x : ℝ) : ℝ := ∫ θ in (0:ℝ)..π,pKernel n k x θ
def pWaveD (n : ℕ) (k x : ℝ) : ℝ := ∫ θ in (0:ℝ)..π,pKernelD n k x θ
def pWaveDD (n : ℕ) (k x : ℝ) : ℝ := ∫ θ in (0:ℝ)..π,pKernelDD n k x θ

theorem pKernel_jet (n : ℕ) (k x θ : ℝ) :
    HasDerivAt (fun y ↦ pKernel n k y θ) (pKernelD n k x θ) x := by
  have H := ((hasDerivAt_id x).const_mul k).mul_const (cos θ)
  convert H.cos.const_mul (sin θ^(2*n)) using 1 <;> simp [pKernel,pKernelD] <;>ring

theorem pKernel_second (n : ℕ) (k x θ : ℝ) :
    HasDerivAt (fun y ↦ pKernelD n k y θ) (pKernelDD n k x θ) x := by
  have H := ((hasDerivAt_id x).const_mul k).mul_const (cos θ)
  convert H.sin.const_mul (-k*sin θ^(2*n)*cos θ) using 1 <;>
    simp [pKernelD,pKernelDD] <;>ring

theorem weight_abs_le (n : ℕ) (θ : ℝ) : |sin θ|^(2*n)≤1 :=
  pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)

theorem pKernelD_bound (n : ℕ) (k x θ : ℝ) : ‖pKernelD n k x θ‖≤|k| := by
  unfold pKernelD
  simp only [Real.norm_eq_abs,abs_mul,abs_neg,abs_pow]
  calc
    _ ≤ |k| * 1*1*1 := by
      apply mul_le_mul _ (abs_sin_le_one _) (abs_nonneg _) (by positivity)
      apply mul_le_mul _ (abs_cos_le_one _) (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (weight_abs_le n θ) (abs_nonneg _)
    _ = _ := by ring

theorem pKernelDD_bound (n : ℕ) (k x θ : ℝ) : ‖pKernelDD n k x θ‖≤|k|^2 := by
  unfold pKernelDD
  simp only [Real.norm_eq_abs,abs_mul,abs_neg,abs_pow]
  calc
    _ ≤ |k|^2*1*1*1 := by
      apply mul_le_mul _ (abs_cos_le_one _) (abs_nonneg _) (by positivity)
      apply mul_le_mul _ (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)) (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (weight_abs_le n θ) (sq_nonneg _)
    _ = _ := by ring

theorem pWave_cont (n : ℕ) (k : ℝ) : Continuous (pWave n k) := by
  unfold pWave
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold pKernel;fun_prop

theorem pWaveD_cont (n : ℕ) (k : ℝ) : Continuous (pWaveD n k) := by
  unfold pWaveD
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold pKernelD;fun_prop

theorem pWave_jet (n : ℕ) (k x : ℝ) : HasDerivAt (pWave n k) (pWaveD n k x) x := by
  have C (y : ℝ) : Continuous (pKernel n k y) := by unfold pKernel;fun_prop
  have D (y : ℝ) : Continuous (pKernelD n k y) := by unfold pKernelD;fun_prop
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=0) (b:=π) (μ:=volume) (F:=pKernel n k) (F':=pKernelD n k)
    (bound:=fun _ ↦ |k|) univ_mem
    (.of_forall fun y ↦ (C y).aestronglyMeasurable)
    ((C x).intervalIntegrable _ _) (D x).aestronglyMeasurable
    (ae_of_all _ fun θ _ y _ ↦ pKernelD_bound n k y θ) intervalIntegrable_const
    (ae_of_all _ fun θ _ y _ ↦ pKernel_jet n k y θ)).2

theorem pWave_second (n : ℕ) (k x : ℝ) : HasDerivAt (pWaveD n k) (pWaveDD n k x) x := by
  have C (y : ℝ) : Continuous (pKernelD n k y) := by unfold pKernelD;fun_prop
  have D (y : ℝ) : Continuous (pKernelDD n k y) := by unfold pKernelDD;fun_prop
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=0) (b:=π) (μ:=volume) (F:=pKernelD n k) (F':=pKernelDD n k)
    (bound:=fun _ ↦ |k|^2) univ_mem
    (.of_forall fun y ↦ (C y).aestronglyMeasurable)
    ((C x).intervalIntegrable _ _) (D x).aestronglyMeasurable
    (ae_of_all _ fun θ _ y _ ↦ pKernelDD_bound n k y θ) intervalIntegrable_const
    (ae_of_all _ fun θ _ y _ ↦ pKernel_second n k y θ)).2

def ibpKernel (n : ℕ) (k x θ : ℝ) : ℝ :=
  (2*(n:ℝ)+1)*sin θ^(2*n)*cos θ*sin (k*x*cos θ)-
    k*x*sin θ^(2*n+2)*cos (k*x*cos θ)

theorem actual_ibp (n : ℕ) (k x θ : ℝ) :
    HasDerivAt (fun y ↦ sin y^(2*n+1)*sin (k*x*cos y)) (ibpKernel n k x θ) θ := by
  have S := (hasDerivAt_sin θ).pow (2*n+1)
  have H := ((hasDerivAt_cos θ).const_mul (k*x)).sin
  apply (S.mul H).congr_deriv
  unfold ibpKernel
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    pow_succ, pow_add,Pi.mul_apply,Pi.pow_apply]
  ring

theorem ibp_integral_zero (n : ℕ) (k x : ℝ) :
    (∫ θ in (0:ℝ)..π,ibpKernel n k x θ)=0 := by
  have C : Continuous (ibpKernel n k x) := by unfold ibpKernel;fun_prop
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π)
    (fun θ _ ↦ actual_ibp n k x θ) (C.intervalIntegrable _ _)
  simpa [zero_pow (by omega : 2*n+1≠0)] using E

/-- Actual regular Poisson wave satisfies the radial transformed
equation after the x^n factor is removed. -/
theorem pWave_eq (n : ℕ) (k x : ℝ) :
    x*pWaveDD n k x+(2*(n:ℝ)+1)*pWaveD n k x+k^2*x*pWave n k x=0 := by
  have A : Continuous (pKernelDD n k x) := by unfold pKernelDD;fun_prop
  have B : Continuous (pKernelD n k x) := by unfold pKernelD;fun_prop
  have C : Continuous (pKernel n k x) := by unfold pKernel;fun_prop
  unfold pWave pWaveD pWaveDD
  simp_rw [←intervalIntegral.integral_const_mul]
  rw [←intervalIntegral.integral_add ((A.const_mul x).intervalIntegrable _ _)
      ((B.const_mul (2*(n:ℝ)+1)).intervalIntegrable _ _)]
  have H := intervalIntegral.integral_add (μ:=volume)
    (((A.const_mul x).add (B.const_mul (2*(n:ℝ)+1))).intervalIntegrable 0 π)
    ((C.const_mul (k^2*x)).intervalIntegrable 0 π)
  simp only [Pi.add_apply] at H
  rw [←H]
  have E : (∫ θ in (0:ℝ)..π,
      x*pKernelDD n k x θ+(2*(n:ℝ)+1)*pKernelD n k x θ+(k^2*x)*pKernel n k x θ) =
      ∫ θ in (0:ℝ)..π,(-k)*ibpKernel n k x θ := by
    apply intervalIntegral.integral_congr
    intro θ _
    unfold pKernelDD pKernelD pKernel ibpKernel
    dsimp only
    rw [pow_add (sin θ)]
    linear_combination -(k^2*x*sin θ^(2*n)*cos (k*x*cos θ))*(sin_sq_add_cos_sq θ)
  rw [E,intervalIntegral.integral_const_mul,ibp_integral_zero,mul_zero]

theorem pWave_zero (n : ℕ) (k : ℝ) : 0 < pWave n k 0 := by
  unfold pWave pKernel
  simp only [mul_zero,zero_mul,cos_zero,mul_one]
  exact integral_sin_pow_pos (2*n)

#print axioms pWave_jet
#print axioms pWave_second
#print axioms pWave_eq
#print axioms pWave_zero
end AdS5CFT4.Moduli.UniformShell
