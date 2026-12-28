import AdS5CFT4.Localization.Hermite
/-! # True tilted Hermite Gram derivative and neighboring-level identities
Differentiate the actual Gaussian polynomial through its already proved
finite collection of tilted moments. The source derivative is physical
multiplication by x, and the neighboring Hermite level identity follows
from the actual Hermite recurrence. No matrix Fourier ansatz enters.
-/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.GapRank

abbrev g:=hermiteGram

theorem gp_deriv(p:ℝ[X])(t:ℝ):
    HasDerivAt (gaussianPoly p) (gaussianPoly (X*p) t) t:=by
  induction p using Polynomial.induction_on' with
  | add p q P Q=>
    have A:(gaussianPoly (p+q))=(fun t↦gaussianPoly p t+gaussianPoly q t):=
      funext (gaussianPoly_add p q)
    rw [A,mul_add,gaussianPoly_add]
    exact P.add Q
  | monomial n a=>
    have A:gaussianPoly (monomial n a)=(fun t↦a*tiltedMoment n t):=
      funext (gaussianPoly_monomial n a)
    have E:X*monomial n a=monomial (n+1) a:=by
      rw [←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial,pow_succ]
      ring
    rw [A,E,gaussianPoly_monomial]
    exact (tiltedMoment_hasDerivAt n t).const_mul a

theorem x_hermite(i:ℕ):X*hermiteR i=hermiteR (i+1)+C (i:ℝ)*hermiteR (i-1):=by
  rw [hermiteR_raise]
  cases i with
  | zero=>simp
  | succ i=>rw [hermiteR_lower];simp only [Nat.add_sub_cancel];ring

theorem gram_deriv(i j:ℕ)(t:ℝ):
    HasDerivAt (g i j) (g (i+1) j t+(i:ℝ)*g (i-1) j t) t:=by
  unfold g hermiteGram
  have A:=gp_deriv (hermiteR i*hermiteR j) t
  rw [←mul_assoc,x_hermite,add_mul,gaussianPoly_add, mul_assoc,gaussianPoly_C_mul] at A
  exact A

theorem gram_deriv_right(i j:ℕ)(t:ℝ):
    HasDerivAt (g i j) (g i (j+1) t+(j:ℝ)*g i (j-1) t) t:=by
  have A:=gram_deriv j i t
  have E:g j i=g i j:=funext (hermiteGram_comm j i)
  rw [E] at A
  change HasDerivAt (g i j) (hermiteGram (j+1) i t+↑j*hermiteGram (j-1) i t) t at A
  rw [hermiteGram_comm (j+1) i,hermiteGram_comm (j-1) i] at A
  exact A

theorem gram_x_comm(i j:ℕ)(t:ℝ):
    g (i+1) j t+(i:ℝ)*g (i-1) j t=
      g i (j+1) t+(j:ℝ)*g i (j-1) t:=
  (gram_deriv i j t).unique (gram_deriv_right i j t)

theorem gram_raise(i j:ℕ)(t:ℝ):
    g (i+1) j t=t*g i j t+(j:ℝ)*g i (j-1) t:=by
  cases j with
  | zero=>simp [g,hermiteGram_zero_right,pow_succ];ring
  | succ j=>exact hermiteGram_both_succ i j t

theorem gram_raise_right(i j:ℕ)(t:ℝ):
    g i (j+1) t=t*g i j t+(i:ℝ)*g (i-1) j t:=by
  have A:=gram_raise j i t
  unfold g at *
  rw [hermiteGram_comm (j+1) i,hermiteGram_comm j i,hermiteGram_comm j (i-1)] at A
  exact A
#print axioms gram_deriv
#print axioms gram_x_comm
#print axioms gram_raise_right
end AdS5CFT4.Localization.GapRank
