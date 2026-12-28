import AdS5CFT4.Localization.HermiteKernel
import Mathlib.MeasureTheory.Integral.Prod

/-! # Exact integral representation of the measured exponential covariance
Squared Hermite projection kernel against the product Gaussian. This is
the two-body measure needed to control uniform connected fluctuations. -/
open Real Filter Set Finset MeasureTheory Matrix Polynomial
open scoped Topology BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.HermiteKernel
open WilsonMultiplicative ExteriorWilson DoubleWilson

abbrev plane := stdGaussian.prod stdGaussian

def orbitalTest (i j : ℕ) (t x : ℝ) := hfun i x*hfun j x*exp (t*x)/(i.factorial:ℝ)

theorem orbital_integrable (i j : ℕ) (t : ℝ) : Integrable (orbitalTest i j t) stdGaussian := by
  unfold orbitalTest
  simpa only [hfun,eval_mul] using (integrable_gaussianPoly (hermiteR i*hermiteR j) t).div_const (i.factorial:ℝ)

theorem orbital_measured (i j : ℕ) (t : ℝ) :
    (∫ x,orbitalTest i j t x ∂stdGaussian)=hermiteGram i j t/(i.factorial:ℝ) := by
  simp [orbitalTest,hfun,integral_div,hermiteGram,gaussianPoly]

def tensor (i j l m : ℕ) (s t : ℝ) (z : ℝ×ℝ) :=
  orbitalTest i j s z.1*orbitalTest l m t z.2

theorem tensor_int (i j l m : ℕ) (s t : ℝ) : Integrable (tensor i j l m s t) plane :=
  (orbital_integrable i j s).mul_prod (orbital_integrable l m t)

theorem tensor_integral (i j l m : ℕ) (s t : ℝ) :
    (∫ z,tensor i j l m s t z ∂plane)=hermiteGram i j s/(i.factorial:ℝ)*(hermiteGram l m t/(l.factorial:ℝ)) := by
  rw [show tensor i j l m s t=fun z ↦ orbitalTest i j s z.1*orbitalTest l m t z.2 by rfl,integral_prod_mul,orbital_measured,orbital_measured]

def kernelTilt (N : ℕ) (s t : ℝ) (z : ℝ×ℝ) :=
  exp (s*z.1)*exp (t*z.2)*(kernel N z.1 z.2)^2

theorem two_point (N : ℕ) (s t : ℝ) (z : ℝ×ℝ) :
    kernelTilt N s t z=∑ i : Fin N,∑ j : Fin N,tensor i j j i s t z := by
  rw [kernelTilt,kernel_fin,pow_two,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl;intro j _
  unfold tensor orbitalTest;ring

theorem tilt_int (N : ℕ) (s t : ℝ) : Integrable (kernelTilt N s t) plane := by
  rw [show kernelTilt N s t=fun z ↦ ∑ i : Fin N,∑ j : Fin N,tensor i j j i s t z from _root_.funext (two_point N s t)]
  exact integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ tensor_int ..))

theorem integral_tilt (N : ℕ) (s t : ℝ) :
    (∫ z,kernelTilt N s t z ∂plane)=(occupied N s*occupied N t).trace := by
  simp_rw [two_point]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ tensor_int ..))]
  simp only [integral_finsetSum _ (fun _ _ ↦ tensor_int ..),tensor_integral,Matrix.trace,
    Matrix.diag_apply,Matrix.mul_apply,occupied_apply]

def difference (N : ℕ) (t : ℝ) (z : ℝ×ℝ) := (exp (t*z.1)-exp (t*z.2))^2*(kernel N z.1 z.2)^2

theorem diff_eq (N : ℕ) (t : ℝ) (z : ℝ×ℝ) : difference N t z=
    kernelTilt N (2*t) 0 z+kernelTilt N 0 (2*t) z-2*kernelTilt N t t z := by
  have ee (x : ℝ) : exp (2*t*x)=exp (t*x)^2 := by rw [←exp_nat_mul];push_cast;ring_nf
  simp [difference,kernelTilt,ee];ring

theorem diff_int (N : ℕ) (t : ℝ) : Integrable (difference N t) plane := by
  simp only [show difference N t=fun z ↦ kernelTilt N (2*t) 0 z+kernelTilt N 0 (2*t) z-2*kernelTilt N t t z
    from _root_.funext (diff_eq N t)]
  exact ((tilt_int ..).add (tilt_int ..)).sub ((tilt_int ..).const_mul _)

theorem connected_pair {N : ℕ} (hN : 0<N) (t : ℝ) :
    (∫ z,difference N t z ∂plane)=2*connected N t t := by
  have Id : occupied N 0=1 := by ext j k;simp [WilsonExchange.occupied_zero,Matrix.one_apply]
  simp_rw [diff_eq]
  have I : Integrable (fun z ↦ kernelTilt N (2*t) 0 z+kernelTilt N 0 (2*t) z) plane :=
    (tilt_int ..).add (tilt_int ..)
  rw [integral_sub I ((tilt_int N t t).const_mul 2),integral_add (tilt_int N (2*t) 0) (tilt_int N 0 (2*t)),
    integral_const_mul,integral_tilt,integral_tilt,integral_tilt,Id,Matrix.one_mul,Matrix.mul_one,
    connected_exact hN,←two_mul]
  ring

#print axioms connected_pair
end AdS5CFT4.Localization.HermiteKernel
