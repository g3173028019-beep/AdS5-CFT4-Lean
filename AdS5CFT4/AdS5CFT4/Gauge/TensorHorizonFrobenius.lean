import AdS5CFT4.Gauge.TensorMomentumCanonical
import Mathlib.RingTheory.PowerSeries.Derivative
/-! Actual tensor horizon regular-singular equation on the lower
frequency half-plane. In u=1−s the original EF tensor row multiplied
by s has coefficient polynomials P,Q,S. Its formal Taylor coefficient
at order m has leading new coefficient
2(m+1)(2m+2+q) a_{m+1}; all other coefficients are at orders ≤m.
Thus q=−2n is the actual nth Matsubara degeneracy, not a fitted
frequency from a special finite-dimensional ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Real Complex PowerSeries
open AdS5CFT4.Gauge.ShearSpectral (black)
open AdS5CFT4.Gauge.TensorMomentum
open scoped PowerSeries
def P (u:ℂ):ℂ:=4*u-10*u^2+10*u^3-5*u^4+u^5
def Q (q u:ℂ):ℂ:=4+2*q+(-4-2*q)*u+6*u^2-4*u^3+u^4
def R (q κ u:ℂ):ℂ:=3*q-κ+κ*u
/-- From the original Fourier row, with s=1−u and derivative
orientation reversal, independently of all horizon ansatzes. -/
theorem horizon_row {q:ℂ} (k:ℝ) {s:ℝ} (hs:0<s) (Y D DD:ℂ):
    (s:ℂ)*dimEF q k s Y (-D) DD=
    P ((1-s:ℝ):ℂ)*DD+Q q ((1-s:ℝ):ℂ)*D+R q ((k:ℂ)^2) ((1-s:ℝ):ℂ)*Y:=by
  unfold dimEF df black P Q R;push_cast
  field_simp [ofReal_ne_zero.mpr hs.ne'] <;>ring
def lowP:ℂ⟦X⟧:=C (-10)*X^2+C 10*X^3-C 5*X^4+X^5
def lowQ (q:ℂ):ℂ⟦X⟧:=C (-4-2*q)*X+C 6*X^2-C 4*X^3+X^4
def seriesR (q κ:ℂ):ℂ⟦X⟧:=C (3*q-κ)+C κ*X
def lowerOp (q κ:ℂ) (Y:ℂ⟦X⟧):ℂ⟦X⟧:=
  lowP*derivative (derivative Y)+lowQ q*derivative Y+seriesR q κ*Y
def residual (q κ:ℂ) (Y:ℂ⟦X⟧):ℂ⟦X⟧:=
  C 4*X*derivative (derivative Y)+C (4+2*q)*derivative Y+lowerOp q κ Y
def indicial (q:ℂ) (m:ℕ):ℂ:=2*((m+1:ℕ):ℂ)*(2*((m+1:ℕ):ℂ)+q)
theorem residual_coeff (q κ:ℂ) (Y:ℂ⟦X⟧) (m:ℕ):
    coeff m (residual q κ Y)=indicial q m*coeff (m+1) Y+coeff m (lowerOp q κ Y):=by
  unfold residual indicial
  rw [mul_assoc (C 4),map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_derivative]
  cases m with
  | zero => simp only [coeff_zero_X_mul,zero_mul,zero_add,Nat.zero_add,Nat.cast_one,mul_one,one_mul] <;>ring
  | succ m =>
    have h:1≤m+1:=by omega
    rw [←pow_one X,coeff_X_pow_mul',if_pos h]
    rw [show m+1-1=m by omega,coeff_derivative,coeff_derivative]
    push_cast;ring
theorem indicial_matsubara (n m:ℕ):
    indicial (-(2:ℂ)*(n:ℂ)) m=0 ↔ m+1=n:=by
  unfold indicial
  have A:((m+1:ℕ):ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero m
  constructor
  · intro e
    have E:(2:ℂ)*((m+1:ℕ):ℂ)+(-(2:ℂ)*(n:ℂ))=0:=by
      exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) A)
    have j:((m+1:ℕ):ℂ)=(n:ℂ):=by linear_combination E/2
    exact_mod_cast j
  · intro e;rw [e];ring
#print axioms horizon_row
#print axioms residual_coeff
#print axioms indicial_matsubara
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

