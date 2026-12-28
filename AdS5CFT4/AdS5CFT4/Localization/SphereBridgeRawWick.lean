import AdS5CFT4.Localization.SphereBridgeChaos
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! # Actual ordinary-polynomial expansion into the measured Hermite basis
This proves the inverse-normal-ordering recursion for arbitrary
finite multivariate polynomials. It makes the preceding finite
correlated Wick Gram applicable to ordinary polynomial matrix
observables, not only those already supplied in Wick form.
-/
noncomputable section
open Complex Finset MvPolynomial Finsupp
open scoped ComplexConjugate Classical
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected
variable {ι:Type*}[Fintype ι]
def wickLinear(u:ι→ℝ):MvPolynomial ι ℂ→ₗ[ℂ]ℂ:=
    (Finsupp.lsum ℂ (fun d:ι→₀ℕ↦(LinearMap.id:ℂ→ₗ[ℂ]ℂ).smulRight (WickReal.chaos d u))).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
theorem wickLinear_read(P:MvPolynomial ι ℂ)(u:ι→ℝ):wickLinear u P=WickReal.wick P u:=rfl
theorem wick_add(P Q:MvPolynomial ι ℂ)(u:ι→ℝ):WickReal.wick (P+Q) u=WickReal.wick P u+WickReal.wick Q u:=by
  simp_rw [←wickLinear_read]
  exact map_add _ _ _
theorem wick_monomial(d:ι→₀ℕ)(a:ℂ)(u:ι→ℝ):
    WickReal.wick (monomial d a) u=a*WickReal.chaos d u:=by
  rw [←wickLinear_read]
  unfold wickLinear
  change Finsupp.lsum ℂ (fun d:ι→₀ℕ↦(LinearMap.id:ℂ→ₗ[ℂ]ℂ).smulRight (WickReal.chaos d u)) (Finsupp.single d a)=_
  rw [Finsupp.lsum_single]
  rfl
theorem wick_const(a:ℂ)(u:ι→ℝ):WickReal.wick (C a) u=a:=by
  change WickReal.wick (monomial 0 a) u=_
  rw [wick_monomial]
  simp [WickReal.chaos,WickReal.h]
theorem h_raise_general(n:ℕ)(x:ℝ):
    (x:ℂ)*WickReal.h n x=WickReal.h (n+1) x+(n:ℂ)*WickReal.h (n-1) x:=by
  cases n with
  | zero=>
    have E:WickReal.h 1 x=x:=by
      change ((h 1 x:ℝ):ℂ)=_;rw [h_one]
    simp [WickReal.h,hermiteR_zero]
    exact (h_one x).symm
  | succ n=>
    have H:=h_recur n x
    have E:(h (n+1+1) x:ℂ)=(x:ℂ)*(h (n+1) x:ℂ)-((n+1:ℕ):ℂ)*(h n x:ℂ):=by exact_mod_cast H
    change (x:ℂ)*(h (n+1) x:ℂ)=(h (n+1+1) x:ℂ)+((n+1:ℕ):ℂ)*(h n x:ℂ)
    rw [E];ring
def otherChaos(d:ι→₀ℕ)(i:ι)(u:ι→ℝ):ℂ:=∏j∈univ.erase i,WickReal.h (d j) (u j)
theorem chaos_split(d:ι→₀ℕ)(i:ι)(u:ι→ℝ):
    WickReal.chaos d u=WickReal.h (d i) (u i)*otherChaos d i u:=by
  unfold WickReal.chaos otherChaos
  exact (Finset.mul_prod_erase _ _ (mem_univ i)).symm
theorem other_add(d:ι→₀ℕ)(i:ι)(u:ι→ℝ):
    otherChaos (single i 1+d) i u=otherChaos d i u:=by
  unfold otherChaos
  apply prod_congr rfl
  intro j J
  simp [Finsupp.single_eq_of_ne (ne_of_mem_erase J)]
theorem other_sub(d:ι→₀ℕ)(i:ι)(u:ι→ℝ):
    otherChaos (d-single i 1) i u=otherChaos d i u:=by
  unfold otherChaos
  apply prod_congr rfl
  intro j J
  simp [Finsupp.tsub_apply,Finsupp.single_eq_of_ne (ne_of_mem_erase J)]
theorem wick_raise(P:MvPolynomial ι ℂ)(i:ι)(u:ι→ℝ):
    WickReal.wick (X i*P+pderiv i P) u=(u i:ℂ)*WickReal.wick P u:=by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d a=>
    rw [MvPolynomial.X,monomial_mul_monomial,one_mul,pderiv_monomial,wick_add,
      wick_monomial,wick_monomial,wick_monomial,chaos_split (single i 1+d) i,
      chaos_split (d-single i 1) i,chaos_split d i,other_add,other_sub]
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.tsub_apply]
    rw [add_comm 1 (d i)]
    have E:=h_raise_general (d i) (u i)
    rw [←mul_assoc,←mul_assoc]
    linear_combination (-(a*otherChaos d i u))*E
  | add a b A B=>
    rw [mul_add,map_add]
    have E:X i*a+X i*b+(pderiv i a+pderiv i b)=(X i*a+pderiv i a)+(X i*b+pderiv i b):=by ring
    rw [E,wick_add,A,B,wick_add,mul_add]
/-- Every ordinary finite polynomial in the actual real coordinates
is represented by an explicitly constructive finite Hermite polynomial.
This is not an expansion of an entire exponential into finitely many
terms; finite Taylor truncations and every polynomial are covered. -/
theorem raw_expansion(F:MvPolynomial ι ℂ):
    ∃P:MvPolynomial ι ℂ,∀u:ι→ℝ,WickReal.wick P u=eval (fun i↦(u i:ℂ)) F:=by
  induction F using MvPolynomial.induction_on with
  | C a=>exact ⟨C a,fun u↦by rw [wick_const,eval_C]⟩
  | add a b A B=>
    obtain ⟨P,H⟩:=A
    obtain ⟨Q,J⟩:=B
    exact ⟨P+Q,fun u↦by rw [wick_add,H,J,eval_add]⟩
  | mul_X F i A=>
    obtain ⟨P,H⟩:=A
    exact ⟨X i*P+pderiv i P,fun u↦by rw [wick_raise,H,eval_mul,eval_X];ring⟩
#print axioms wick_raise
#print axioms raw_expansion
end AdS5CFT4.Localization.SphereBridge
