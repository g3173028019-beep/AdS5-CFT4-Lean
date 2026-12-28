import AdS5CFT4.Localization.Planar
import Mathlib.RingTheory.PowerSeries.Exp

/-! # The exact finite-N loop equation in the 't Hooft coupling
Use u=λ/4 and h=1/(2N). This is the formal Taylor series of the actual
finite Laguerre observable, not a postulated loop equation. After multiplying
by exp(hu) all odd powers of h cancel from the differential equation.
The passage to convergent measured observables is in WilsonGenusSum. -/
open PowerSeries
open scoped PowerSeries
noncomputable section
namespace AdS5CFT4.Localization.WilsonGenus

def step (N : ℕ) : ℝ := (2*(N:ℝ))⁻¹
def lagCoeff (N n : ℕ) : ℝ := (N.choose (n+1):ℝ)/((N:ℝ)^(n+1)*n.factorial)
def lag (N : ℕ) : PowerSeries ℝ := PowerSeries.mk (lagCoeff N)
def expo (h : ℝ) : PowerSeries ℝ := PowerSeries.mk (fun n ↦ h^n/(n.factorial:ℝ))
def series (N : ℕ) := expo (step N)*lag N
def raw (N n : ℕ) : ℝ := coeff n (series N)

private theorem binomial_step (N j : ℕ) :
    ((j:ℝ)+2)*(N.choose (j+2):ℝ) = ((N:ℝ)-j-1)*(N.choose (j+1):ℝ) := by
  by_cases hj : j+1≤N
  · have h : (N.choose (j+2):ℝ)*((j:ℝ)+1+1) =
        (N.choose (j+1):ℝ)*((N:ℝ)-(j+1)) := by
      exact_mod_cast (Nat.choose_succ_right_eq N (j+1) |>.trans (by rfl) : _)
    linarith only [h]
  · rw [Nat.choose_eq_zero_of_lt (by omega : N<j+2),Nat.choose_eq_zero_of_lt (by omega : N<j+1)]
    simp

theorem lag_step {N : ℕ} (hN : 0<N) (j : ℕ) :
    ((j:ℝ)+1)*(j+2)*lagCoeff N (j+1) =
       (1-2*step N*(j+1))*lagCoeff N j := by
  have h : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hf : (j.factorial:ℝ)≠0 := by positivity
  have d : 1-2*step N*(j+1) = ((N:ℝ)-j-1)/N := by
    unfold step;field_simp [h];ring
  rw [d]
  unfold lagCoeff
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ (N:ℝ) (j+1)]
  have hj : (j:ℝ)+1≠0 := by positivity
  field_simp [h,hf,hj]
  first | exact binomial_step N j | linear_combination (norm:=ring_nf) ((j:ℝ)+1)*(binomial_step N j)

theorem expo_derivative (h : ℝ) : derivative (expo h) = C h*expo h := by
  ext n
  simp only [coeff_derivative,expo,coeff_mk,coeff_C_mul,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,pow_succ]
  field_simp [show (n.factorial:ℝ)≠0 by positivity,show (n:ℝ)+1≠0 by positivity]

/-- Laguerre parameter-shift equation; terms are arranged in shift/constant
form to make both the n=0 boundary and the dying end n=N explicit. -/
theorem underlying_laguerre {N : ℕ} (hN : 0<N) :
    X*derivative (derivative (lag N)) + C (2:ℝ)*derivative (lag N) +
      C (2*step N)*(X*derivative (lag N)) + C (2*step N-1)*lag N = 0 := by
  ext n
  cases n with
  | zero =>
    simp only [map_add,map_zero,coeff_zero_X_mul,coeff_C_mul,coeff_derivative,lag,coeff_mk,
      Nat.cast_zero,zero_add,one_mul,mul_one,mul_zero,add_zero]
    have h := lag_step hN 0
    norm_num at h
    linear_combination (norm:=ring_nf) h
  | succ m =>
    simp only [map_add,map_zero,coeff_succ_X_mul,coeff_C_mul,coeff_derivative,lag,coeff_mk,
      Nat.cast_succ]
    have H := lag_step hN (m+1)
    push_cast at H
    linear_combination (norm:=ring_nf) H

/-- The differential equation of the *actual finite-rank formal series*:
u W''+2W'=(1+h² u)W, h=1/(2N). -/
theorem exact_loop_equation {N : ℕ} (hN : 0<N) :
    X*derivative (derivative (series N))+(2:PowerSeries ℝ)*derivative (series N) =
      series N+(C ((step N)^2))*(X*series N) := by
  have H := congrArg (fun F : PowerSeries ℝ ↦ expo (step N)*F) (underlying_laguerre hN)
  simp only [mul_zero] at H
  simp only [series,Derivation.leibniz,smul_eq_mul,map_add,expo_derivative,derivative_C,
    mul_zero,zero_mul,add_zero,zero_add]
  simp only [map_sub,map_mul,map_one,map_pow,map_ofNat] at H ⊢
  linear_combination (norm:=ring_nf) H

theorem raw_zero {N : ℕ} (hN : 0<N) : raw N 0=1 := by
  simp [raw,series,coeff_mul,expo,lag,lagCoeff,show (N:ℝ)≠0 by exact_mod_cast hN.ne']

theorem raw_one {N : ℕ} (hN : 0<N) : raw N 1=1/2 := by
  have h := congrArg (coeff (R:=ℝ) 0) (exact_loop_equation hN)
  simp only [map_add,coeff_zero_X_mul,coeff_C_mul,coeff_ofNat_mul,coeff_derivative,
    Nat.cast_zero,zero_add,mul_one,mul_zero,add_zero] at h
  change 2*raw N 1=raw N 0 at h
  rw [raw_zero hN] at h;linarith

theorem raw_recurrence {N : ℕ} (hN : 0<N) (n : ℕ) :
    ((n:ℝ)+2)*(n+3)*raw N (n+2)=raw N (n+1)+(step N)^2*raw N n := by
  have h := congrArg (coeff (R:=ℝ) (n+1)) (exact_loop_equation hN)
  simp only [map_add,coeff_succ_X_mul,coeff_C_mul,coeff_ofNat_mul,coeff_derivative,Nat.cast_succ] at h
  unfold raw
  linear_combination (norm:=ring_nf) h

#print axioms raw_recurrence
end AdS5CFT4.Localization.WilsonGenus
