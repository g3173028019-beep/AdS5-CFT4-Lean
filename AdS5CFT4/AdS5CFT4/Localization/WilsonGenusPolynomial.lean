import AdS5CFT4.Localization.WilsonGenusODE
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Finite genus polynomials for all orders in λ
After removing n!(n+1)!, the finite-N Taylor coefficient is an integer
polynomial in h²=1/(4N²), with nonnegative coefficients. Its constant
coefficient is one; its linear coefficient is (n−1)n(n+1)/3. -/
open Polynomial
noncomputable section
namespace AdS5CFT4.Localization.WilsonGenus

def genus : ℕ → ℕ[X]
  | 0 => 1
  | 1 => 1
  | n+2 => genus (n+1) + C ((n+1)*(n+2))*(X*genus n)

def value (p : ℕ[X]) (x : ℝ) := p.eval₂ (Nat.castRingHom ℝ) x
def denom (n : ℕ) : ℝ := (n.factorial:ℝ)*(n+1).factorial

theorem denom_pos (n : ℕ) : 0<denom n := by unfold denom;positivity
theorem denom_succ (n : ℕ) : denom (n+1)=((n:ℝ)+1)*(n+2)*denom n := by
  unfold denom; rw [Nat.factorial_succ (n+1),Nat.factorial_succ n];push_cast;ring

theorem value_step (n : ℕ) (x : ℝ) :
    value (genus (n+2)) x = value (genus (n+1)) x+((n:ℝ)+1)*(n+2)*x*value (genus n) x := by
  simp [value,genus];ring

theorem raw_as_genus {N : ℕ} (hN : 0<N) :
    ∀ n,raw N n=value (genus n) ((step N)^2)/denom n
  | 0 => by simp [raw_zero hN,value,genus,denom]
  | 1 => by norm_num [raw_one hN,value,genus,denom]
  | n+2 => by
    have r := raw_recurrence hN n
    rw [raw_as_genus hN (n+1),raw_as_genus hN n] at r
    rw [value_step,denom_succ (n+1)]
    push_cast
    field_simp [(denom_pos _).ne',show (n:ℝ)+1+1≠0 by positivity,
      show (n:ℝ)+1+2≠0 by positivity]
    rw [denom_succ n] at r ⊢
    field_simp [(denom_pos _).ne',show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity] at r
    linear_combination (norm:=ring_nf) r

theorem genus_zero : ∀ n,(genus n).coeff 0=1
  | 0 => by simp [genus]
  | 1 => by simp [genus]
  | n+2 => by rw [genus,coeff_add,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero,genus_zero (n+1)]

theorem genus_one : ∀ n,((genus n).coeff 1 : ℝ)=((n:ℝ)-1)*n*(n+1)/3
  | 0 => by rw [genus,Polynomial.coeff_one];norm_num
  | 1 => by rw [genus,Polynomial.coeff_one];norm_num
  | n+2 => by
    rw [genus,coeff_add,coeff_C_mul,(coeff_X_mul (genus n) 0),genus_zero]
    push_cast
    rw [genus_one (n+1)]
    push_cast;ring

theorem value_nonneg (p : ℕ[X]) {x : ℝ} (hx : 0≤x) : 0≤value p x := by
  rw [value,Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx n)

theorem value_le_one (p : ℕ[X]) {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) : value p x ≤ value p 1 := by
  simp only [value,Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) (Nat.cast_nonneg _)

theorem divX_value (p : ℕ[X]) (x : ℝ) :
    value p x=(p.coeff 0:ℝ)+x*value p.divX x := by
  have h := congrArg (fun q : ℕ[X] ↦ value q x) (Polynomial.X_mul_divX_add p)
  simpa [value,add_comm] using h.symm

theorem divX_mass (p : ℕ[X]) : value p.divX 1 ≤ value p 1 := by
  have h := divX_value p 1
  linarith [Nat.cast_nonneg (α:=ℝ) (p.coeff 0)]

theorem mass_bound : ∀ n,value (genus n) 1 ≤ (2:ℝ)^n*n.factorial
  | 0 => by simp [genus,value]
  | 1 => by norm_num [genus,value]
  | n+2 => by
    rw [value_step,mul_one]
    apply (add_le_add (mass_bound (n+1)) (mul_le_mul_of_nonneg_left (mass_bound n) (by positivity))).trans
    rw [Nat.factorial_succ (n+1),Nat.factorial_succ n,pow_succ (2:ℝ) (n+1),pow_succ]
    push_cast
    nlinarith only [show 0≤(2:ℝ)^n*(n.factorial:ℝ)*((n:ℝ)+1)*(3*n+4) by positivity]

#print axioms raw_as_genus
#print axioms genus_one
end AdS5CFT4.Localization.WilsonGenus
