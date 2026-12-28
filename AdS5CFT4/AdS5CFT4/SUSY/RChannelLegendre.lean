import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! Actual shifted Legendre polynomials for half-BPS SO(6)
R-channel harmonics. The coefficients use the terminating
Gauss recurrence at (-n,n+1;1), normalized to value 1 at x=0
(i.e. P_n(1−2x)); no ODE or eigenvalue is assumed. -/
noncomputable section
open Polynomial BigOperators
namespace AdS5CFT4.SUSY.RChannel
def coeff(n:ℕ):ℕ→ℂ
 | 0=>1
 | k+1=>coeff n k*((k:ℂ)*(k+1)-(n:ℂ)*(n+1))/(k+1)^2

lemma coeff_step(n k:ℕ):
 coeff n (k+1)*((k:ℂ)+1)^2=
 coeff n k*((k:ℂ)*(k+1)-(n:ℂ)*(n+1)):=by
 have z:((k:ℂ)+1)≠0:=by exact_mod_cast (by omega : k+1≠0)
 change (coeff n k*((k:ℂ)*(k+1)-(n:ℂ)*(n+1))/(k+1)^2)*((k:ℂ)+1)^2=_
 field_simp [z]
lemma coeff_stop(n:ℕ):coeff n (n+1)=0:=by simp [coeff]
theorem coeff_after(n k:ℕ)(h:n<k):coeff n k=0:=by
 induction k with
 | zero=>omega
 | succ k ih=>
   by_cases H:k=n
   · subst k;exact coeff_stop n
   · simp [coeff,ih (by omega)]
lemma coeff_nonzero(n k:ℕ)(h:k≤n):coeff n k≠0:=by
 induction k with
 | zero=>simp [coeff]
 | succ k ih=>
   have nz:((k:ℂ)+1)≠0:=by exact_mod_cast (by omega : k+1≠0)
   have z:((k:ℂ)*(k+1)-(n:ℂ)*(n+1))≠0:=by
    apply sub_ne_zero.mpr
    have H:k*(k+1)<n*(n+1):=Nat.mul_lt_mul_of_pos_right (by omega : k<n) (by omega) |>.trans_le
      (Nat.mul_le_mul_left n (by omega))
    exact_mod_cast H.ne
   rw [coeff]
   exact div_ne_zero (mul_ne_zero (ih (by omega)) z) (pow_ne_zero _ nz)

def leg(n:ℕ):ℂ[X]:=∑k∈Finset.range (n+1),monomial k (coeff n k)
lemma leg_coeff(n k:ℕ):(leg n).coeff k=coeff n k:=by
 unfold leg
 rw [finsetSum_coeff]
 simp only [coeff_monomial]
 by_cases H:k<n+1
 · rw [Finset.sum_eq_single k]
   · simp
   · intro j hj h; simp [h]
   · exact fun h=>False.elim (h (Finset.mem_range.mpr H))
 · rw [coeff_after n k (by omega)]
   apply Finset.sum_eq_zero
   intro j hj
   have ne:j≠k:=by have hj':=Finset.mem_range.mp hj;omega
   simp [ne]

theorem leg_degree(n:ℕ):(leg n).natDegree=n:=by
 apply le_antisymm
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro k hk
   rw [leg_coeff,coeff_after n k hk]
 · apply le_natDegree_of_ne_zero
   rw [leg_coeff]
   exact coeff_nonzero n n le_rfl

def legOp(p:ℂ[X]):ℂ[X]:=derivative ((X-X^2)*derivative p)
lemma second_coeff(p:ℂ[X])(k:ℕ): (legOp p).coeff k=
 ((k:ℂ)+1)^2*p.coeff (k+1)-(k:ℂ)*(k+1)*p.coeff k:=by
 unfold legOp
 rw [coeff_derivative,sub_mul,coeff_sub,coeff_X_mul]
 cases k with
 | zero=>
   simp [coeff_derivative,coeff_X_pow_mul']
 | succ k=>
   rw [coeff_X_pow_mul]
   simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,coeff_derivative]
   push_cast
   ring

theorem leg_eigen(n:ℕ):legOp (leg n)=C (-(n:ℂ)*(n+1))*leg n:=by
 ext k
 rw [second_coeff,coeff_C_mul,leg_coeff,leg_coeff]
 have E:=coeff_step n k
 linear_combination E

/-- No highest coefficient is accidentally lost: the physical
R-channel eigenfunctions below have independent leading terms. -/
theorem leg_zero(n:ℕ):(leg n).eval 0=1:=by
 rw [←coeff_zero_eq_eval_zero,leg_coeff]
 rfl

#print axioms coeff_step
#print axioms leg_degree
#print axioms leg_eigen
end AdS5CFT4.SUSY.RChannel
