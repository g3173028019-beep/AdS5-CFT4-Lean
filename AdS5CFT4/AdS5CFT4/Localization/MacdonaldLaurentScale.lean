import Mathlib
/-! # Laurent coefficient representation of the actual compact torus measure
The q-shift is the ring homomorphism z↦qz on a genuine Laurent polynomial,
not a postulated coefficient recurrence. -/
open LaurentPolynomial Finset
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
abbrev LP:=LaurentPolynomial ℝ
def scaleMonoid(q:ℝ)(hq:q≠0):Multiplicative ℤ→*LP where
  toFun n:=C (q^(Multiplicative.toAdd n))*T (Multiplicative.toAdd n)
  map_one':=by simp
  map_mul' a b:=by
    change C (q^(Multiplicative.toAdd a+Multiplicative.toAdd b))*T
      (Multiplicative.toAdd a+Multiplicative.toAdd b)=_
    rw [zpow_add₀ hq,map_mul,T_add];ring
def scaleLaurent(q:ℝ)(hq:q≠0):LP→+*LP:=
  (AddMonoidAlgebra.lift ℝ LP ℤ (scaleMonoid q hq)).toRingHom
theorem scale_monomial(q:ℝ)(hq:q≠0)(n:ℤ)(a:ℝ):
    scaleLaurent q hq (C a*T n)=C (a*q^n)*T n:=by
  unfold scaleLaurent
  rw [←single_eq_C_mul_T]
  change AddMonoidAlgebra.lift ℝ LP ℤ (scaleMonoid q hq) (AddMonoidAlgebra.single n a)=_
  rw [AddMonoidAlgebra.lift_single]
  change a • (C (q^n)*T n)=_
  rw [Algebra.smul_def]
  have H:algebraMap ℝ LP a=C a:=rfl
  rw [H,←mul_assoc,←map_mul]
theorem scale_coeff(q:ℝ)(hq:q≠0)(P:LP)(n:ℤ):
    (scaleLaurent q hq P).coeff n=q^n*P.coeff n:=by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ=>rw [map_add,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Finsupp.add_apply,hP,hQ,mul_add]
  | C_mul_T m a=>
    rw [scale_monomial,←single_eq_C_mul_T,←single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single_apply]
    by_cases H:m=n <;> simp [H,mul_comm]
theorem scale_const(q:ℝ)(hq:q≠0)(P:LP):
    (scaleLaurent q hq P).coeff 0=P.coeff 0:=by rw [scale_coeff,zpow_zero,one_mul]
def posProd(q:ℝ)(m k:ℕ):LP:=∏j∈range m,(1-C (q^(j+k))*T 1)
def negProd(q:ℝ)(m k:ℕ):LP:=∏j∈range m,(1-C (q^(j+k))*T (-1))
def compactWeight(q:ℝ)(m:ℕ):LP:=posProd q m 0*negProd q m 0
def plusWeight(q:ℝ)(m:ℕ):LP:=posProd q m 1*negProd q m 0
def minusWeight(q:ℝ)(m:ℕ):LP:=posProd q m 0*negProd q m 1
theorem shifted_weight(q:ℝ)(hq:q≠0)(m:ℕ):
    scaleLaurent q hq (minusWeight q m)=plusWeight q m:=by
  unfold minusWeight plusWeight posProd negProd
  rw [map_mul,map_prod,map_prod]
  congr 1
  · apply prod_congr rfl;intro i _
    rw [map_sub,map_one,scale_monomial]
    simp [pow_succ]
  · apply prod_congr rfl;intro i _
    rw [map_sub,map_one,scale_monomial]
    have H:q^(i+1)*q^(-1:ℤ)=q^(i+0):=by simp [pow_succ,hq]
    rw [H]
theorem root_pair(q:ℝ)(m:ℕ):
    compactWeight q (m+1)=((1-T (1:ℤ))*(1-T (-1:ℤ)))*(posProd q m 1*negProd q m 1):=by
  unfold compactWeight posProd negProd
  rw [prod_range_succ',prod_range_succ']
  simp only [Nat.add_zero,pow_zero,map_one,one_mul]
  ring
theorem root_plus_pair(q:ℝ)(m:ℕ):
    plusWeight q (m+1)=((1-C (q^(m+1))*T (1:ℤ))*(1-T (-1:ℤ)))*(posProd q m 1*negProd q m 1):=by
  unfold plusWeight posProd negProd
  rw [prod_range_succ _ m,prod_range_succ']
  simp only [Nat.add_zero,pow_zero,map_one,one_mul]
  ring
theorem root_minus_pair(q:ℝ)(m:ℕ):
    minusWeight q (m+1)=((1-T (1:ℤ))*(1-C (q^(m+1))*T (-1:ℤ)))*(posProd q m 1*negProd q m 1):=by
  unfold minusWeight posProd negProd
  rw [prod_range_succ',prod_range_succ _ m]
  simp only [Nat.add_zero,pow_zero,map_one,one_mul]
  ring
theorem root_unit:(T (1:ℤ):LP)*T (-1)=1:=by rw [←T_add];norm_num
theorem weights_sum(q:ℝ)(m:ℕ):
    plusWeight q (m+1)+minusWeight q (m+1)=C (1+q^(m+1))*compactWeight q (m+1):=by
  rw [root_plus_pair,root_minus_pair,root_pair,map_add,map_one]
  linear_combination -(1-C (q^(m+1)))*(posProd q m 1*negProd q m 1)*root_unit
#print axioms scale_coeff
#print axioms shifted_weight
#print axioms weights_sum
end AdS5CFT4.Localization.MacdonaldLine
