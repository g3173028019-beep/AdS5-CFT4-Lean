import AdS5CFT4.Moduli.D3PolygonCoulombMoments
/-! At fixed source radius, each genuine Green Gegenbauer coefficient
of degree k is a polynomial of degree at most k in the polarized
linear coordinate. Explicit binomial expansion from the project's
actual inverse-quadratic-square Green generating polynomial. -/
noncomputable section
open Polynomial Finset AdS5CFT4.Moduli.Multipoles
open scoped Polynomial BigOperators
namespace AdS5CFT4.Moduli.Polygon
lemma gegen_coeff_term(b c:ℂ)(j r k:ℕ):
 (((j:ℂ[X])+1)*((C (2*b)*X)^r*(-(C c*X^2))^(j-r)*(j.choose r:ℂ[X]))).coeff k=
 if k=r+2*(j-r) then ((j:ℂ)+1)*(2*b)^r*(-c)^(j-r)*(j.choose r:ℂ) else 0:=by
 have A:(C (2*b)*X)^r=C ((2*b)^r)*X^r:=by rw [mul_pow,map_pow]
 have B:(-(C c*X^2))^(j-r)=C ((-c)^(j-r))*X^(2*(j-r)):=by
  rw [←neg_mul,←map_neg,mul_pow,←map_pow,←pow_mul]
 have H:((j:ℂ[X])+1)*((C (2*b)*X)^r*(-(C c*X^2))^(j-r)*(j.choose r:ℂ[X]))=
   C (((j:ℂ)+1)*(2*b)^r*(-c)^(j-r)*(j.choose r:ℂ))*X^(r+2*(j-r)):=by
  rw [A,B,show (j:ℂ[X])+1=C ((j:ℂ)+1) by simp,
    show (j.choose r:ℂ[X])=C (j.choose r:ℂ) by simp]
  calc
   _=(C ((j:ℂ)+1)*C ((2*b)^r)*C ((-c)^(j-r))*C (j.choose r:ℂ))*
       (X^r*X^(2*(j-r))):=by ring
   _=_:=by rw [←map_mul,←map_mul,←map_mul,←pow_add]
 rw [H,Polynomial.coeff_C_mul_X_pow]
theorem gegen_formula(k:ℕ)(b c:ℂ):
 gegen k b c= ∑j∈range (k+1),∑r∈range (j+1),
   if k=r+2*(j-r) then ((j:ℂ)+1)*(2*b)^r*(-c)^(j-r)*(j.choose r:ℂ) else 0:=by
 unfold gegen approxG geom2 arg
 rw [Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j hj
 rw [sub_eq_add_neg,add_pow,Finset.mul_sum,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro r hr
 exact gegen_coeff_term b c j r k
theorem all_gegen_from_powers {n:ℕ}(b d:Fin n→ℂ)(c:ℂ)(k:ℕ)
 (h:∀r≤k,∑a,b a^r=∑a,d a^r):
 (∑a,gegen k (b a) c)=∑a,gegen k (d a) c:=by
 simp only [gegen_formula]
 rw [Finset.sum_comm,Finset.sum_comm (s:=univ)]
 apply Finset.sum_congr rfl
 intro j hj
 rw [Finset.sum_comm,Finset.sum_comm (s:=univ)]
 apply Finset.sum_congr rfl
 intro r hr
 by_cases E:k=r+2*(j-r)
 · simp only [if_pos E]
   have hrle:r≤k:=by
    have A:=Finset.mem_range.mp hj
    have B:=Finset.mem_range.mp hr
    omega
   have P(z:ℂ):((j:ℂ)+1)*(2*z)^r*(-c)^(j-r)*(j.choose r:ℂ)=
      (((j:ℂ)+1)*2^r*(-c)^(j-r)*(j.choose r:ℂ))*z^r:=by rw [mul_pow];ring
   simp only [P,←Finset.mul_sum,h r hrle]
 · simp [E]
#print axioms gegen_formula
#print axioms all_gegen_from_powers
end AdS5CFT4.Moduli.Polygon
