import AdS5CFT4.Localization.SchurGasHalfSums
/-! # Controlled small-nome traces, not formal power series
Real q→0⁺. Actual paired sums with explicit geometric tails.
The cancellation of the q term in S₁ is from the first two
distinct Fourier levels. Retain the true finite remainders before
comparing the physical rank-two Schur index.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
theorem tail1{q:ℝ}(Q:0<q)(Q1:q<1)(m:ℕ):
    0≤ (∑'n:ℕ,scaled1 q (n+m)) ∧ (∑'n:ℕ,scaled1 q (n+m))≤q^m/(1-q):=by
  have T:Summable (fun n:ℕ↦scaled1 q (n+m)):=(summable_nat_add_iff m).mpr (scaled1_sum Q Q1)
  have G:Summable (fun n:ℕ↦q^(n+m)):=(summable_nat_add_iff m).mpr (summable_geometric_of_lt_one Q.le Q1)
  refine ⟨tsum_nonneg (fun n↦(scaled1_bound Q _).1),?_⟩
  apply ((T.tsum_le_tsum (fun n↦(scaled1_bound Q _).2) G)).trans_eq
  simp_rw [pow_add,tsum_mul_right,tsum_geometric_of_lt_one Q.le Q1]
  ring
theorem tail2{q:ℝ}(Q:0<q)(Q1:q<1)(m:ℕ):
    0≤ (∑'n:ℕ,scaled2 q (n+m)) ∧ (∑'n:ℕ,scaled2 q (n+m))≤(q^2)^m/(1-q^2):=by
  have Q2:q^2<1:=by nlinarith
  have T:Summable (fun n:ℕ↦scaled2 q (n+m)):=(summable_nat_add_iff m).mpr (scaled2_sum Q Q1)
  have G:Summable (fun n:ℕ↦(q^2)^(n+m)):=(summable_nat_add_iff m).mpr (summable_geometric_of_lt_one (sq_nonneg _) Q2)
  refine ⟨tsum_nonneg (fun n↦(scaled2_bound Q _).1),?_⟩
  apply ((T.tsum_le_tsum (fun n↦(scaled2_bound Q _).2) G)).trans_eq
  simp_rw [pow_add,tsum_mul_right,tsum_geometric_of_lt_one (sq_nonneg _) Q2]
  ring

private theorem power_le{q:ℝ}(Q:0<q)(Q1:q≤1){m n:ℕ}(H:m≤n):q^n≤q^m:=
  pow_le_pow_of_le_one Q.le Q1 H

theorem S1_error{q:ℝ}(Q:0<q)(Qh:q≤1/2):|S1 q-(1+2*q^2)|≤5*q^3:=by
  have Q1:q<1:=by linarith
  have B:=tail1 Q Q1 3
  have T0:(∑'n:ℕ,scaled1 q (n+3))≤2*q^3:=by
    apply B.2.trans
    rw [div_le_iff₀ (by linarith : 0<1-q)]
    nlinarith [mul_nonneg (pow_nonneg Q.le 3) (show 0≤1-2*q by linarith)]
  have E:(scaled1 q 0+scaled1 q 1+scaled1 q 2)+(∑'n:ℕ,scaled1 q (n+3))=S1 q:=by
    have J:= (scaled1_sum Q Q1).sum_add_tsum_nat_add 3
    simpa only [sum_range_succ,sum_range_zero,zero_add,S1] using J
  have P0:scaled1 q 0-(1-q+q^2)= -q^3/(1+q):=by
    unfold scaled1;norm_num;field_simp [show 1+q≠0 by linarith];ring
  have P1:scaled1 q 1-q= -q^4/(1+q^3):=by
    unfold scaled1;norm_num;field_simp [show 1+q^3≠0 by positivity];ring
  have P2:scaled1 q 2-q^2= -q^7/(1+q^5):=by
    unfold scaled1;norm_num;field_simp [show 1+q^5≠0 by positivity];ring
  have B0:q^3/(1+q)≤q^3:=div_le_self (by positivity) (by linarith)
  have B1:q^4/(1+q^3)≤q^3:=
    (div_le_self (by positivity) (le_add_of_nonneg_right (pow_nonneg Q.le _))).trans (power_le Q Q1.le (by decide : 3≤4))
  have B2:q^7/(1+q^5)≤q^3:=
    (div_le_self (by positivity) (le_add_of_nonneg_right (pow_nonneg Q.le _))).trans (power_le Q Q1.le (by decide : 3≤7))
  have N0:0≤q^3/(1+q):=by positivity
  have N1:0≤q^4/(1+q^3):=by positivity
  have N2:0≤q^7/(1+q^5):=by positivity
  rw [neg_div] at P0 P1 P2
  rw [abs_le]
  constructor <;> linarith [B.1,T0,pow_nonneg Q.le 3]

theorem S2_error{q:ℝ}(Q:0<q)(Qh:q≤1/2):|S2 q-(1-2*q+4*q^2)|≤11*q^3:=by
  have Q1:q<1:=by linarith
  have B:=tail2 Q Q1 2
  have T0:(∑'n:ℕ,scaled2 q (n+2))≤2*q^3:=by
    apply B.2.trans
    have E:(q^2)^2=q^4:=by ring
    rw [E]
    apply (div_le_div_of_nonneg_right (power_le Q Q1.le (by decide : 3≤4)) (by nlinarith : 0≤1-q^2)).trans
    rw [div_le_iff₀ (by nlinarith : 0<1-q^2)]
    have N:0≤1-2*q^2:=by nlinarith
    nlinarith [mul_nonneg (pow_nonneg Q.le 3) N]
  have E:scaled2 q 0+scaled2 q 1+(∑'n:ℕ,scaled2 q (n+2))=S2 q:=by
    have J:=(scaled2_sum Q Q1).sum_add_tsum_nat_add 2
    simpa only [sum_range_succ,sum_range_zero,zero_add,S2] using J
  have P0:scaled2 q 0-(1-2*q+3*q^2)= -(q^3*(4+3*q)/(1+q)^2):=by
    unfold scaled2;norm_num;field_simp [show 1+q≠0 by linarith];ring
  have P1:scaled2 q 1-q^2= -(q^5*(2+q^3)/(1+q^3)^2):=by
    unfold scaled2;norm_num;field_simp [show 1+q^3≠0 by positivity];ring
  have B0:q^3*(4+3*q)/(1+q)^2≤6*q^3:=by
    apply (div_le_self (by positivity) (by nlinarith)).trans
    have H:q^3*(4+3*q)≤q^3*6:=mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg Q.le _)
    simpa only [mul_comm (q^3) 6] using H
  have B1:q^5*(2+q^3)/(1+q^3)^2≤3*q^3:=by
    have C:0≤q^3:=by positivity
    have D:q^3≤1:=pow_le_one₀ Q.le Q1.le
    have J:q^5*(2+q^3)≤q^3*(2+q^3):=mul_le_mul_of_nonneg_right (power_le Q Q1.le (by decide : 3≤5)) (by positivity)
    apply (div_le_self (by positivity) (by nlinarith)).trans (J.trans ?_)
    have H:q^3*(2+q^3)≤q^3*3:=mul_le_mul_of_nonneg_left (by linarith) C
    simpa only [mul_comm (q^3) 3] using H
  have N0:0≤q^3*(4+3*q)/(1+q)^2:=by positivity
  have N1:0≤q^5*(2+q^3)/(1+q^3)^2:=by positivity
  rw [abs_le]
  constructor <;>linarith [B.1,T0,pow_nonneg Q.le 3]
#print axioms S1_error
#print axioms S2_error
end AdS5CFT4.Localization.SchurGas
