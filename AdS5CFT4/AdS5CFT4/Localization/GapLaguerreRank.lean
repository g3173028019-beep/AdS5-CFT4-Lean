import Mathlib
/-! # Actual rank-indexed finite Laguerre polynomials
L_n(u)=sum choose(n,k) u^k/k!, A_N=sum_(j<N)L_j.
All rank shifts and the differential equation below follow
coefficientwise from Pascal and finite binomial identities.
These will apply to the measured Hermite diagonal Gram, rather
than an independently fitted rank recurrence.
-/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.GapRank

def LP(n:ℕ):ℝ[X]:=∑k∈range (n+1),C ((n.choose k:ℝ)/(k.factorial:ℝ))*X^k
def AP(n:ℕ):ℝ[X]:=∑k∈range n,C ((n.choose (k+1):ℝ)/(k.factorial:ℝ))*X^k

theorem LP_coeff(n k:ℕ):(LP n).coeff k=(n.choose k:ℝ)/(k.factorial:ℝ):=by
  unfold LP
  by_cases H:k ≤ n
  · simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Finset.mem_range,H]
  · rw [Nat.choose_eq_zero_of_lt (by omega:n < k)]
    simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Finset.mem_range,show ¬k < n+1 by omega]

theorem AP_coeff(n k:ℕ):(AP n).coeff k=(n.choose (k+1):ℝ)/(k.factorial:ℝ):=by
  unfold AP
  by_cases H:k < n
  · simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Finset.mem_range,H]
  · rw [Nat.choose_eq_zero_of_lt (by omega:n < k+1)]
    simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Finset.mem_range,H]

theorem AP_zero:AP 0=0:=by simp [AP]
theorem LP_zero:LP 0=1:=by simp [LP]
theorem AP_succ(n:ℕ):AP (n+1)=AP n+LP n:=by
  ext k
  rw [Polynomial.coeff_add,AP_coeff,AP_coeff,LP_coeff,Nat.choose_succ_succ,Nat.cast_add]
  ring

theorem AP_sum(n:ℕ):AP n=∑j∈range n,LP j:=by
  induction n with
  | zero=>simp [AP]
  | succ n ih=>rw [AP_succ,ih,sum_range_succ]

theorem LP_derivative(n:ℕ):(LP n).derivative=AP n:=by
  ext k
  rw [coeff_derivative,LP_coeff,AP_coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp [show (k.factorial:ℝ)≠0 by positivity,show (k:ℝ)+1≠0 by positivity] <;>ring

theorem choose_shift(n k:ℕ):
    (n.choose k:ℝ)*(n+1)=((n+1).choose k:ℝ)*(n+1-k:ℝ):=by
  by_cases H:k ≤ n+1
  · exact_mod_cast (show n.choose k*(n+1)=(n+1).choose k*(n+1-k) from Nat.choose_mul_succ_eq n k)
  · rw [Nat.choose_eq_zero_of_lt (by omega:n < k),Nat.choose_eq_zero_of_lt (by omega:n+1 < k)]
    simp

theorem choose_step(n k:ℕ):
    (n.choose (k+1):ℝ)*(k+1)=(n.choose k:ℝ)*(n-k:ℝ):=by
  by_cases H:k ≤ n
  · exact_mod_cast (show n.choose (k+1)*(k+1)=n.choose k*(n-k) from Nat.choose_succ_right_eq n k)
  · rw [Nat.choose_eq_zero_of_lt (by omega:n < k+1),Nat.choose_eq_zero_of_lt (by omega:n < k)]
    simp

theorem LP_delta(n:ℕ):
    C (n+1:ℝ)*(LP (n+1)-LP n)=X*AP (n+1):=by
  ext k
  cases k with
  | zero=>simp [LP_coeff,coeff_C_mul,coeff_sub]
  | succ k=>
    rw [coeff_C_mul,coeff_sub,LP_coeff,LP_coeff,coeff_X_mul,AP_coeff,Nat.choose_succ_succ,Nat.cast_add,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have A:=choose_shift n k
    have B:=choose_step (n+1) k
    push_cast at B
    field_simp [show (k.factorial:ℝ)≠0 by positivity,show (k:ℝ)+1≠0 by positivity]
    have T:(n.choose k:ℝ)+(n.choose (k+1):ℝ)=((n+1).choose (k+1):ℝ):=by
      rw [Nat.choose_succ_succ,Nat.cast_add]
    have M: (n.choose k:ℝ)*(n+1)=((n+1).choose (k+1):ℝ)*(k+1):=A.trans B.symm
    simp only [Nat.succ_eq_add_one]
    linear_combination (norm:=ring_nf) M-((k:ℝ)+1)*T

theorem AP_prev(n:ℕ):
    X*(AP (n+1)).derivative=C (n:ℝ)*AP (n+1)-C (n+1:ℝ)*AP n:=by
  ext k
  cases k with
  | zero=>simp [AP_coeff,coeff_C_mul,coeff_sub];ring
  | succ k=>
    rw [coeff_X_mul,coeff_derivative,AP_coeff,coeff_sub,coeff_C_mul,coeff_C_mul,AP_coeff,AP_coeff]
    have A:=choose_shift n (k+2)
    have E:k.succ=k+1:=rfl
    rw [E] at *
    field_simp [show ((k+1).factorial:ℝ)≠0 by positivity]
    push_cast at A ⊢
    linear_combination (norm:=ring_nf) A

theorem AP_ode(n:ℕ):
    X*(AP (n+1)).derivative.derivative+(X+C 2)*(AP (n+1)).derivative=C (n:ℝ)*AP (n+1):=by
  rw [add_mul]
  ext k
  cases k with
  | zero=>
    simp only [coeff_add,coeff_X_mul_zero,coeff_C_mul,coeff_derivative,AP_coeff,Nat.cast_zero,zero_add,
      one_mul,zero_add,Nat.factorial_one,Nat.factorial_zero,Nat.cast_one,div_one]
    have E:=choose_step (n+1) 1
    push_cast at E
    linear_combination E
  | succ k=>
    simp only [coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative,AP_coeff,Nat.cast_succ]
    rw [show k+1+1=k+2 by omega]
    have E:=choose_step (n+1) (k+2)
    push_cast at E
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    field_simp [show (k.factorial:ℝ)≠0 by positivity,show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity]
    linear_combination (norm:=ring_nf) E

#print axioms AP_sum
#print axioms LP_delta
#print axioms AP_prev
#print axioms AP_ode
end AdS5CFT4.Localization.GapRank
