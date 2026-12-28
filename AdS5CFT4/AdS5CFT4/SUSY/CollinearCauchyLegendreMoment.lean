import AdS5CFT4.SUSY.RChannelLegendreNorm
/-! Actual shifted Legendre moments against all monomials. Applying
the verified Rodrigues integration by parts to t^(n+k) followed by
the independently normalized Beta integral produces the factorial
coefficients of the collinear k_{2(n+1)} Cauchy representation. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Complex Polynomial MeasureTheory RChannel
open scoped Interval

def betaPolynomial(a b:ℕ):ℝ[X]:=X^a*(1-X)^b

lemma actual_beta_polynomial(a b:ℕ):
    moment (betaPolynomial a b)=(a.factorial:ℝ)*(b.factorial:ℝ)/((a+b+1).factorial:ℝ):=by
  have A:0<((a:ℂ)+1).re:=by simp;positivity
  have B:0<((b:ℂ)+1).re:=by simp;positivity
  have H:=Complex.betaIntegral_eq_Gamma_mul_div ((a:ℂ)+1) ((b:ℂ)+1) A B
  simp only [Complex.Gamma_nat_eq_factorial] at H
  rw [show ((a:ℂ)+1)+((b:ℂ)+1)=((a+b+1:ℕ):ℂ)+1 by push_cast;ring,
    Complex.Gamma_nat_eq_factorial] at H
  unfold Complex.betaIntegral at H
  simp only [add_sub_cancel_right,Complex.cpow_natCast] at H
  unfold moment betaPolynomial
  simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_one]
  have K:(∫ x in (0:ℝ)..1,((x:ℂ)^a*(1-(x:ℂ))^b))=
      ((∫x in (0:ℝ)..1,x^a*(1-x)^b):ℝ):=by
    simp_rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_pow,
      ←Complex.ofReal_mul,intervalIntegral.integral_ofReal]
  rw [K] at H
  apply Complex.ofReal_injective
  push_cast
  exact H

theorem actual_legendre_monomial_below(n m:ℕ)(H:m<n):
    (∫t in (0:ℝ)..1,(realLeg n).eval t*t^m)=0:=by
  have E:gram (X^m) (realLeg n)=0:=orthogonal_degree n _ (by rw [natDegree_X_pow];exact H)
  simpa [gram,moment,mul_comm] using E

theorem actual_legendre_monomial_above(n k:ℕ):
    (∫t in (0:ℝ)..1,(realLeg n).eval t*t^(n+k))=
      (-1:ℝ)^n*((n+k).factorial:ℝ)^2/((k.factorial:ℝ)*((n+n+k+1).factorial:ℝ)):=by
  have E:=repeated_parts n n le_rfl ((X:ℝ[X])^(n+k))
  rw [rodrigues,gram_constR,iterate_derivative_X_pow_eq_smul,
      show n+k-n=k by omega] at E
  have D:((n+k).descFactorial n:ℝ)=((n+k).factorial:ℝ)/(k.factorial:ℝ):=by
    apply (eq_div_iff (by positivity)).2
    exact_mod_cast (by
      have J:=Nat.factorial_mul_descFactorial (by omega : n≤n+k)
      rw [show n+k-n=k by omega] at J
      exact (Nat.mul_comm _ _).trans J)
  have F:gram ((X:ℝ[X])^k) (rod n)=moment (betaPolynomial (n+k) n):=by
    unfold gram rod betaPolynomial
    rw [←mul_assoc,←pow_add,add_comm k n]
  have G:gram ((X:ℝ[X])^(n+k)) (realLeg n)=∫t in (0:ℝ)..1,(realLeg n).eval t*t^(n+k):=by
    unfold gram moment
    simp only [eval_mul,eval_pow,eval_X,mul_comm]
  rw [Polynomial.smul_eq_C_mul,
    gram_constL,D,F,actual_beta_polynomial,G] at E
  have T:n+k+n+1=n+n+k+1:=by omega
  rw [T] at E
  have N:(n.factorial:ℝ)≠0:=by positivity
  apply mul_left_cancel₀ N
  rw [E]
  field_simp

#print axioms actual_beta_polynomial
#print axioms actual_legendre_monomial_above
end AdS5CFT4.SUSY.CollinearCauchy
