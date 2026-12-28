import AdS5CFT4.Perturbative.SpinContinuumGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fast fixed-charge asymptotics of actual string energy densities

The positive energy density sqrt(J²+λ A(x)) of a horizontal instantaneous
string has a uniform integrable bound after rest-energy subtraction. This
permits an arbitrary continuous nonnegative spatial strain profile, including
its zeros. Order of limits between planar and large-spin remains separate.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Filter Set MeasureTheory Real
open scoped Topology
set_option linter.unusedSimpArgs false

def energy (J lam : ℝ) (A : ℝ→ℝ) : ℝ := ∫ x in 0..1,Real.sqrt (J^2+lam*A x)
def scaled (n : ℕ) (lam a : ℝ) := a/(1+Real.sqrt (1+lam*a*(dx n)^2))
theorem rationalized (n : ℕ) {lam a : ℝ} (hl : 0<lam) (ha : 0≤a) :
    (((n:ℝ)+1)/lam)*(Real.sqrt (((n:ℝ)+1)^2+lam*a)-((n:ℝ)+1))= scaled n lam a := by
  let J:ℝ:=n+1
  have hj:0<J:=by unfold J;positivity
  have d:=dx_total n
  have h : Real.sqrt (J^2+lam*a)=J*Real.sqrt (1+lam*a*(dx n)^2) := by
    have hS : J^2+lam*a=J^2*(1+lam*a*(dx n)^2) := by
      change J*dx n=1 at d
      linear_combination -(lam*a)*(1+J*dx n)*d
    rw [hS,Real.sqrt_mul (sq_nonneg J),Real.sqrt_sq hj.le]
  change J/lam*(Real.sqrt (J^2+lam*a)-J)=_
  rw [h,scaled]
  have S:=Real.sq_sqrt (show 0≤1+lam*a*(dx n)^2 by positivity)
  have z : 1+Real.sqrt (1+lam*a*(dx n)^2)≠0:=by positivity
  field_simp [hl.ne',z]
  change J*dx n=1 at d
  linear_combination J^2*S+(lam*a)*(1+J*dx n)*d

theorem scaled_cont {lam : ℝ} (A : ℝ→ℝ) (c : Continuous A) (n : ℕ) :
    Continuous (fun x=>scaled n lam (A x)) := by
  unfold scaled;apply c.div (by fun_prop) (fun x=>by positivity)

theorem scaled_limit (lam a : ℝ) : Tendsto (fun n=>scaled n lam a) atTop (𝓝 (a/2)) := by
  have c : ContinuousAt (fun t : ℝ=>a/(1+Real.sqrt (1+lam*a*t^2))) 0 := by fun_prop (disch:=positivity)
  simpa [Function.comp_def,scaled,show (1:ℝ)+1=2 by norm_num] using c.tendsto.comp dx_limit

theorem string_energy_limit {lam : ℝ} (A : ℝ→ℝ) (c : Continuous A) (hA : ∀ x,0≤A x) (hl : 0<lam) :
    Tendsto (fun n : ℕ=>(((n:ℝ)+1)/lam)*(energy ((n:ℝ)+1) lam A-((n:ℝ)+1)))
      atTop (𝓝 ((∫ x in 0..1,A x)/2)) := by
  have C (n : ℕ) : Continuous (fun x=>Real.sqrt (((n:ℝ)+1)^2+lam*A x)) := by fun_prop
  have I (n : ℕ) :
      (((n:ℝ)+1)/lam)*(energy ((n:ℝ)+1) lam A-((n:ℝ)+1))=
      ∫ x in 0..1,scaled n lam (A x) := by
    simp only [←rationalized n hl (hA _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((C n).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,one_smul,energy]
  have limit:=MeasureTheory.tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (F:=fun n x=>scaled n lam (A x)) (f:=fun x=>A x/2) A
    (fun n=>(scaled_cont A c n).aestronglyMeasurable)
    ((c.intervalIntegrable (μ:=volume) 0 1).1)
    (fun n=>Filter.Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤scaled n lam (A x) by unfold scaled;positivity [hA x])]
      unfold scaled
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (hA x) (Real.sqrt_nonneg (1+lam*A x*(dx n)^2))])
    (Filter.Eventually.of_forall fun x=>scaled_limit lam (A x))
  simp only [I]
  simpa only [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_div] using limit

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.string_energy_limit
