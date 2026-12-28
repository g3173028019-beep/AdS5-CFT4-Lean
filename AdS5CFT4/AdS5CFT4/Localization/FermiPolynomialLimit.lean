import AdS5CFT4.Localization.FermiGrand
import AdS5CFT4.Localization.D5Occupation

/-! # All polynomial exponential moments of the orbital ensemble
Every nonlinear approximation below is evaluated in the actual finite
Gaussian waves, not in a distribution with compact support imposed on it.
The continuum polynomial expectations are independently computed against
the already measured planar semicircle. -/
open Real Set Finset Filter MeasureTheory Matrix Polynomial
open scoped Topology BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.FermiSpectrum
open WilsonMultiplicative ExteriorWilson DoubleWilson HermiteKernel

def avg (N : ℕ) (t : ℝ) (f : ℝ → ℝ) :=
  (∑ j,∫ x,rotate N t j x^2*f (exp (t*x)) ∂stdGaussian)/(N:ℝ)
def target (u : ℝ) (f : ℝ → ℝ) := semicircle (fun x ↦ f (exp (sqrt u*x)))

private theorem ee (k : ℕ) (s x : ℝ) : exp (s*x)^k=exp ((k:ℝ)*s*x) := by
  rw [←exp_natCast_mul];congr 1;ring

private theorem weighted_poly (N : ℕ) (s : ℝ) (j : Fin N) (p : ℝ[X]) (x : ℝ) :
    rotate N s j x^2*p.eval (exp (s*x)) =
      ∑ k∈range (p.natDegree+1),p.coeff k*(rotate N s j x^2*exp ((k:ℝ)*s*x)) := by
  rw [eval_eq_sum_range,Finset.mul_sum]
  apply sum_congr rfl;intro k _;rw [ee];ring

theorem avg_poly_int (N : ℕ) (s : ℝ) (j : Fin N) (p : ℝ[X]) :
    Integrable (fun x ↦ rotate N s j x^2*p.eval (exp (s*x))) stdGaussian := by
  simp_rw [weighted_poly]
  exact integrable_finsetSum _ (fun k _ ↦ ((rotated_source N s ((k:ℝ)*s) j).1).const_mul _)

theorem avg_poly {N : ℕ} (hN : 0<N) (s : ℝ) (p : ℝ[X]) :
    avg N s p.eval=∑ k∈range (p.natDegree+1),p.coeff k*wilson N ((k:ℝ)*s) := by
  have row (j : Fin N) : (∫ x,rotate N s j x^2*p.eval (exp (s*x)) ∂stdGaussian)=
      ∑ k∈range (p.natDegree+1),p.coeff k*(∫ x,rotate N s j x^2*exp ((k:ℝ)*s*x) ∂stdGaussian) := by
    simp_rw [weighted_poly]
    rw [integral_finsetSum (Finset.range (p.natDegree+1)) (fun (k : ℕ) _ ↦ ((rotated_source N s ((k:ℝ)*s) j).1).const_mul (p.coeff k))]
    simp only [integral_const_mul]
  simp only [avg,row]
  rw [Finset.sum_comm,Finset.sum_div]
  apply sum_congr rfl;intro k _
  rw [←Finset.mul_sum,sum_moments,←one_trace hN]
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  field_simp

theorem target_poly (u : ℝ) (p : ℝ[X]) :
    target u p.eval=∑ k∈range (p.natDegree+1),p.coeff k*semicircle (fun x ↦ exp ((k:ℝ)*sqrt u*x)) := by
  have e (x : ℝ) : sqrt (4-x^2)*p.eval (exp (sqrt u*x)) =
      ∑ k∈range (p.natDegree+1),p.coeff k*(sqrt (4-x^2)*exp ((k:ℝ)*sqrt u*x)) := by
    rw [eval_eq_sum_range,Finset.mul_sum];apply sum_congr rfl;intro k _;rw [ee];ring
  unfold target semicircle
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ by apply Continuous.intervalIntegrable;fun_prop)]
  simp only [intervalIntegral.integral_const_mul,Finset.mul_sum]
  apply sum_congr rfl;intro k _;ring

theorem polynomial_limit {u : ℝ} (hu : 0≤u) (p : ℝ[X]) :
    Tendsto (fun N : ℕ ↦ avg N (sqrt (u/N)) p.eval) atTop (𝓝 (target u p.eval)) := by
  rw [target_poly]
  have each (k : ℕ) : Tendsto (fun N : ℕ ↦ wilson N ((k:ℝ)*sqrt (u/N))) atTop
      (𝓝 (semicircle (fun x ↦ exp ((k:ℝ)*sqrt u*x)))) := by
    have H := wilson_planar_semicircle ((k:ℝ)^2*u) (by positivity)
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at H
    apply H.congr;intro N
    rw [show (k:ℝ)^2*u/(N:ℝ)=(k:ℝ)^2*(u/N) by ring,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _)]
  refine (tendsto_finsetSum _ (fun k _ ↦ (each k).const_mul (p.coeff k))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N h using (avg_poly h _ p).symm

#print axioms polynomial_limit
end AdS5CFT4.Localization.FermiSpectrum
