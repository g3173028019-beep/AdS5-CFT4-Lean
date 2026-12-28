import AdS5CFT4.Localization.SphereBridgeOU
import AdS5CFT4.Localization.SphereGaussianPair
/-! # Measured polynomial joint Hermite kernel at arbitrary correlation
The actual product Gaussian integration is justified for all finite
polynomial degrees by a finite binomial expansion into integrable
products. Fubini and the independently proved conditional Stein
identity give the weighted orthogonal Hermite Gram.
-/
noncomputable section
open MeasureTheory Polynomial Real Finset
namespace AdS5CFT4.Localization.SphereBridge
open SphereGaussianPair (P μ moment_i)
theorem poly_i(p:ℝ[X]):Integrable (fun x:ℝ↦p.eval x) stdGaussian:=by
  simpa using integrable_gaussianPoly p 0
theorem shifted_power_i(p:ℝ[X])(n:ℕ)(rho c:ℝ):
    Integrable (fun z:P↦p.eval z.1*(rho*z.1+c*z.2)^n) μ:=by
  have E(z:P):p.eval z.1*(rho*z.1+c*z.2)^n=
      ∑k∈range (n+1),(rho^k*c^(n-k)*(n.choose k:ℝ))*
        ((p*X^k).eval z.1*z.2^(n-k)):=by
    rw [add_pow,mul_sum]
    apply sum_congr rfl
    intro k K
    simp [mul_pow];ring
  simp_rw [E]
  apply integrable_finsetSum
  intro k K
  exact ((poly_i (p*X^k)).mul_prod (moment_i (n-k))).const_mul _
theorem shifted_poly_i(p q:ℝ[X])(rho c:ℝ):
    Integrable (fun z:P↦p.eval z.1*q.eval (rho*z.1+c*z.2)) μ:=by
  induction q using Polynomial.induction_on' with
  | add a b A B=>
    apply (A.add B).congr
    exact Filter.Eventually.of_forall (fun z↦by
      change p.eval z.1*a.eval (rho*z.1+c*z.2)+p.eval z.1*b.eval (rho*z.1+c*z.2)=p.eval z.1*(a+b).eval (rho*z.1+c*z.2)
      rw [eval_add,mul_add])
  | monomial n v=>
    have H:= (shifted_power_i p n rho c).const_mul v
    apply H.congr
    exact Filter.Eventually.of_forall (fun z↦by dsimp only;rw [eval_monomial];ring)
theorem hermite_pair_read(m n:ℕ)(rho c:ℝ)(S:rho^2+c^2=1):
    (∫z:P,h m z.1*h n (rho*z.1+c*z.2) ∂μ)=
      if m=n then rho^n*(n.factorial:ℝ) else 0:=by
  change (∫z:P,(hermiteR m).eval z.1*(hermiteR n).eval (rho*z.1+c*z.2) ∂μ)=_
  rw [integral_prod _ (shifted_poly_i (hermiteR m) (hermiteR n) rho c)]
  change (∫x:ℝ,∫y:ℝ,h m x*h n (rho*x+c*y) ∂stdGaussian ∂stdGaussian)=_
  simp_rw [integral_const_mul,actual_mehler n rho c _ S]
  have E(x:ℝ):h m x*(rho^n*h n x)=rho^n*(h m x*h n x):=by ring
  simp_rw [E]
  rw [integral_const_mul]
  have G:(∫x:ℝ,h m x*h n x ∂stdGaussian)=if m=n then (m.factorial:ℝ) else 0:=by
    have E:=hermiteGram_zero_source m n
    simpa [hermiteGram,gaussianPoly,h] using E
  rw [G]
  by_cases H:m=n
  · subst n;simp
  · simp [H]
#print axioms shifted_poly_i
#print axioms hermite_pair_read
end AdS5CFT4.Localization.SphereBridge
