import AdS5CFT4.Protected.BKSRankTwoMarkedGram
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open MvPolynomial Finset
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_right)
open scoped Classical BigOperators
local notation "A₀" => (X (0:Fin 3):InvPoly)
local notation "B₀" => (X (1:Fin 3):InvPoly)
local notation "C₀" => (X (2:Fin 3):InvPoly)
def rank2BetaMoment(m:ℕ):ℂ:=∑s∈range (m+1),(-1:ℂ)^s*(m.choose s:ℂ)/(2*(s:ℂ)+1)
lemma rank2_div_binomial(p q m:ℕ)(hm:m≤min p q):rank2DivState p q m=∑s∈range (m+1),C ((-1:ℂ)^s*(m.choose s:ℂ))*rank2Marked s (p-s) (q-s):=by
 have hp:m≤p:=hm.trans (min_le_left _ _)
 have hq:m≤q:=hm.trans (min_le_right _ _)
 rw [rank2DivState,invDiscr,sub_eq_neg_add,add_pow,sum_mul]
 apply sum_congr rfl;intro s hs
 have h:s≤m:=by have:=mem_range.mp hs;omega
 rw [neg_pow,←pow_mul,mul_pow]
 calc
  _=(((-1:InvPoly)^s)*(m.choose s:InvPoly))*(A₀^(m-s)*A₀^(p-m))*B₀^(2*s)*(C₀^(m-s)*C₀^(q-m)):=by unfold rank2Source;ring
  _=_:=by
    rw [←pow_add,←pow_add,show m-s+(p-m)=p-s by omega,show m-s+(q-m)=q-s by omega]
    simp only [rank2Marked,map_mul,map_natCast,map_pow,map_neg,map_one];ring
theorem actual_rank2_Div_Gram(p q m:ℕ)(hm:m≤min p q):rank2InvGram (rank2Source p q) (rank2DivState p q m)=rank2BetaMoment m*rank2SourceNorm p q:=by
 rw [rank2_div_binomial p q m hm]
 unfold rank2InvGram
 rw [map_sum,inner_sum_right]
 simp only [map_mul,invPull_C]
 have T(s:ℕ):Gaussian.inner (invPull 2 (rank2Source p q)) (C ((-1:ℂ)^s)*C (m.choose s:ℂ)*invPull 2 (rank2Marked s (p-s) (q-s)))=((-1:ℂ)^s*(m.choose s:ℂ))*rank2InvGram (rank2Source p q) (rank2Marked s (p-s) (q-s)):=by
   rw [←map_mul (C:ℂ→+*Poly 2 2),inner_const_mul_actual_right]
   rfl
 simp_rw [T]
 rw [rank2BetaMoment,sum_mul]
 apply sum_congr rfl;intro s hs
 have h:s≤min p q:=by have:=mem_range.mp hs;omega
 rw [actual_rank2_source_marked_ratio p q s h]
 simp only [div_eq_mul_inv];ring
theorem actual_rank2_Newton_moment(p q m:ℕ)(hm:m≤min p q):
 Gaussian.inner (invPull 2 (rank2Source p q)) (rank2Newton p q m)/rank2SourceNorm p q=rank2NewtonCoeff p q m*rank2BetaMoment m:=by
 rw [actual_rank2_Newton_state p q m hm,inner_const_mul_actual_right]
 change rank2NewtonCoeff p q m*rank2InvGram (rank2Source p q) (rank2DivState p q m)/rank2SourceNorm p q=_
 rw [actual_rank2_Div_Gram p q m hm]
 field_simp [rank2SourceNorm_ne_zero p q]
#print axioms rank2_div_binomial
#print axioms actual_rank2_Div_Gram
#print axioms actual_rank2_Newton_moment
end AdS5CFT4.Protected.TwoLoopBPS
