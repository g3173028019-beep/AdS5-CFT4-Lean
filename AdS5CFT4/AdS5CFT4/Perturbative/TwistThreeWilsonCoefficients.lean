import AdS5CFT4.Perturbative.TwistThreeWilsonPolynomial
import Mathlib.Data.Nat.Choose.Basic

/-! # Exact hypergeometric coefficients of the constructed Baxter polynomial.
The following elementary binomial identity verifies the Wilson recurrence's
closed coefficients without assuming an external hypergeometric solution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistThreeWilson
open Complex Finset
set_option linter.unusedSimpArgs false

def signedBin (M n : ℕ) : ℂ := (-1:ℂ)^n*(M.choose n:ℂ)*((M+n).choose n:ℂ)

theorem signed_recurrence (M n : ℕ) (h : n≤M) :
    signedBin M (n+1)*((n:ℂ)+1)^2 =
      signedBin M n*((n:ℂ)-M)*((n:ℂ)+M+1) := by
  have a : (M.choose (n+1):ℂ)*((n:ℂ)+1)=(M.choose n:ℂ)*((M:ℂ)-n) := by
    have A : (M.choose (n+1):ℂ)*((n:ℂ)+1)=(M.choose n:ℂ)*((M-n:ℕ):ℂ):=by exact_mod_cast Nat.choose_succ_right_eq M n
    simpa only [Nat.cast_sub h] using A
  have b : ((M+n+1).choose (n+1):ℂ)*((n:ℂ)+1)=
      ((M+n).choose n:ℂ)*((M:ℂ)+n+1) := by
    have B:=Nat.add_one_mul_choose_eq (M+n) n
    exact_mod_cast B.symm.trans (Nat.mul_comm _ _)
  calc
    _=(-1:ℂ)^(n+1)*((M.choose (n+1):ℂ)*((n:ℂ)+1))*
      (((M+n+1).choose (n+1):ℂ)*((n:ℂ)+1)) := by unfold signedBin;rw [Nat.add_assoc];ring
    _=_ := by rw [a,b,pow_succ,signedBin];ring

/-- The genuine coefficient times (n!)² is the elementary signed product. -/
theorem weighted_coefficient (M n : ℕ) (h:n≤M) :
    coefficient M n*(n.factorial:ℂ)^2=signedBin M n := by
  induction n with
  | zero => simp [coefficient,signedBin]
  | succ n ih =>
      have hn:((n:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero n
      have E:=ih (by omega)
      apply mul_right_cancel₀ (pow_ne_zero 2 hn)
      calc
        _=coefficient M (n+1)*((n:ℂ)+1)^4*(n.factorial:ℂ)^2 := by
          simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ];ring
        _=signedBin M n*((n:ℂ)-M)*((n:ℂ)+M+1) := by
          rw [recurrence]
          linear_combination (((n:ℂ)-M)*((n:ℂ)+M+1))*E
        _=_ := (signed_recurrence M n (by omega)).symm

theorem derivative_weight (M n : ℕ) (h : n+1≤M) :
    coefficient M (n+1)*(n.factorial:ℂ)*((n+1).factorial:ℂ)=signedBin M (n+1)/((n:ℂ)+1) := by
  have hn:((n:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero n
  apply (eq_div_iff hn).mpr
  rw [←weighted_coefficient M (n+1) h]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  ring

end AdS5CFT4.Perturbative.TwistThreeWilson
#print axioms AdS5CFT4.Perturbative.TwistThreeWilson.weighted_coefficient
