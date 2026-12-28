import AdS5CFT4.Localization.JointHermiteGapModes
/-! # Actual even coefficient expansion of the finite-rank gap polynomial
The Hermite Gram construction is independently even. Pairing the
actual finite coefficient sum at z and −z leaves precisely the
even coefficients. This avoids an assumption on polynomial parity
or on the Jacobi polynomial numerator at finite rank.
-/
noncomputable section
open Real Finset Polynomial
namespace AdS5CFT4.Localization.GapBorel
open JointHermite

theorem paired(f:ℕ→ℝ)(h:ℕ):
    (∑i∈range (2*h),f i)=∑j∈range h,(f (2*j)+f (2*j+1)):=by
  induction h with
  | zero=>simp
  | succ h ih=>
    rw [show 2*(h+1)=2*h+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

theorem even_power(z:ℝ)(h:ℕ):(-z)^(2*h)=z^(2*h):=by
  rw [pow_mul,pow_mul,neg_sq]

theorem odd_power(z:ℝ)(h:ℕ):(-z)^(2*h+1)= -z^(2*h+1):=by
  rw [pow_succ,even_power,pow_succ]
  ring

theorem even_part(P:ℝ[X])(z:ℝ):
    (P.eval z+P.eval (-z))/2=
      ∑h∈range (P.natDegree+1),P.coeff (2*h)*z^(2*h):=by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree<2*(P.natDegree+1) by omega),
    Polynomial.eval_eq_sum_range' (show P.natDegree<2*(P.natDegree+1) by omega),paired,paired,
    ←sum_add_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro h _
  rw [even_power,odd_power]
  ring

theorem actual_even(n:ℕ)(z:ℝ):
    gapWeight n z=∑h∈range ((gapPolynomial (n+2)).natDegree+1),
       (gapPolynomial (n+2)).coeff (2*h)*z^(2*h):=by
  rw [←even_part]
  unfold gapWeight
  rw [gap_polynomial_even]
  ring
#print axioms actual_even
end AdS5CFT4.Localization.GapBorel
