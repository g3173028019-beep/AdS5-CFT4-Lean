import AdS5CFT4.Perturbative.TwistThreeWilsonHarmonic

/-! The second logarithmic OPE kernel is a genuine degree-m
Legendre polynomial coefficient functional with denominator k².
Its value −2H_m² follows from the original adjacent-degree
binomial difference, not from plugging in a predicted spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistThreeWilson
open Finset

def squareSummand(m k:ℕ):ℚ:=rationalSummand m k/(k:ℚ)
def squareSum(m:ℕ):ℚ:=∑ k∈range m,squareSummand m (k+1)

theorem mixed_choose_avg(m k:ℕ)(hk:0<k)(hm:k≤m+1):
    (rationalSummand (m+1) k+rationalSummand m k)/2=
      (-1:ℚ)^k*((m+1).choose k:ℚ)*((m+k).choose k:ℚ)/(k:ℚ):=by
  have a0 : (m.choose k:ℚ)*((m:ℚ)+1)=((m+1).choose k:ℚ)*((m+1-k:ℕ):ℚ) := by
    exact_mod_cast Nat.choose_mul_succ_eq m k
  rw [Nat.cast_sub hm,Nat.cast_add,Nat.cast_one] at a0
  have b0 : ((m+k).choose k:ℚ)*((m:ℚ)+k+1)=((m+k+1).choose k:ℚ)*((m:ℚ)+1) := by
    have H:=Nat.choose_mul_succ_eq (m+k) k
    rw [show m+k+1-k=m+1 by omega] at H
    exact_mod_cast H
  have H:((m:ℚ)+1)*(((m+1).choose k:ℚ)*((m+k+1).choose k:ℚ)+
    (m.choose k:ℚ)*((m+k).choose k:ℚ))=
    ((m:ℚ)+1)*(2*((m+1).choose k:ℚ)*((m+k).choose k:ℚ)):=by
    linear_combination (-( (m+1).choose k:ℚ))*b0+((m+k).choose k:ℚ)*a0
  have E:=mul_left_cancel₀ (show (m:ℚ)+1≠0 by positivity) H
  unfold rationalSummand
  rw [show m+1+k=m+k+1 by omega]
  calc
    _=(-1:ℚ)^k/(2*(k:ℚ))*(((m+1).choose k:ℚ)*((m+k+1).choose k:ℚ)+
      (m.choose k:ℚ)*((m+k).choose k:ℚ)):=by ring
    _=_:=by rw [E];ring

theorem square_summand_step(m k:ℕ)(hk:0<k)(hm:k≤m+1):
    squareSummand (m+1) k-squareSummand m k=
      (rationalSummand (m+1) k+rationalSummand m k)/((m:ℚ)+1):=by
  unfold squareSummand
  rw [←sub_div,summand_difference m k hk hm]
  -- the previous identity's RHS has one extra 1/k
  have E:=mixed_choose_avg m k hk hm
  calc
    _=2/((m:ℚ)+1)*((-1:ℚ)^k*((m+1).choose k:ℚ)*((m+k).choose k:ℚ)/(k:ℚ)):=by ring
    _=_:=by rw [← E];ring

theorem square_sum_step(m:ℕ):squareSum (m+1)-squareSum m=
    (rationalSum (m+1)+rationalSum m)/((m:ℚ)+1):=by
  have A:(∑ k∈range (m+1),squareSummand m (k+1))=squareSum m:=by
    rw [sum_range_succ,squareSum]
    simp [squareSummand,rationalSummand,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
  have B:(∑ k∈range (m+1),rationalSummand m (k+1))=rationalSum m:=by
    rw [sum_range_succ,rationalSum]
    simp [rationalSummand,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
  unfold squareSum at *
  rw [←A,←sum_sub_distrib]
  calc
    _=∑ k∈range (m+1),(rationalSummand (m+1) (k+1)+rationalSummand m (k+1))/((m:ℚ)+1):=by
      apply sum_congr rfl
      intro k hk
      exact square_summand_step m (k+1) (by omega) (by have :=mem_range.mp hk;omega)
    _=_:=by rw [←sum_div,sum_add_distrib,B];rfl

theorem square_harmonic_identity(m:ℕ):squareSum m= -2*(harmonic m)^2:=by
  induction m with
  | zero=>simp [squareSum,harmonic]
  | succ m ih=>
    have S:=square_sum_step m
    rw [harmonic_identity,harmonic_identity,ih,harmonic_succ] at S
    rw [harmonic_succ]
    push_cast at *
    have N:((m:ℚ)+1)≠0:=by positivity
    field_simp [N] at S ⊢
    linear_combination S

#print axioms square_harmonic_identity
end AdS5CFT4.Perturbative.TwistThreeWilson
