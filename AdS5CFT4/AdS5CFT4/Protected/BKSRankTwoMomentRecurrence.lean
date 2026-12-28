import AdS5CFT4.Protected.BKSRankTwoNewtonMoment
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset
open scoped Classical BigOperators
lemma rank2Beta_extend(m:ℕ):rank2BetaMoment m=∑s∈range (m+2),(-1:ℂ)^s*(m.choose s:ℂ)/(2*(s:ℂ)+1):=by
 unfold rank2BetaMoment
 symm;rw [sum_range_succ];simp [Nat.choose_succ_self]
lemma rank2Beta_zero:rank2BetaMoment 0=1:=by simp [rank2BetaMoment]
theorem rank2Beta_recurrence(m:ℕ):(2*(m:ℂ)+3)*rank2BetaMoment (m+1)=2*((m:ℂ)+1)*rank2BetaMoment m:=by
 apply sub_eq_zero.mp
 rw [rank2Beta_extend m]
 unfold rank2BetaMoment
 rw [mul_sum,mul_sum,←sum_sub_distrib]
 calc
  _=∑s∈range (m+2),(-1:ℂ)^s*((m+1).choose s:ℂ):=by
   apply sum_congr rfl;intro s hs
   have h:s≤m+1:=by have:=mem_range.mp hs;omega
   have E:=congrArg (fun a:ℕ=>(a:ℂ)) (Nat.choose_mul_succ_eq m s)
   simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] at E
   have Z:2*(s:ℂ)+1≠0:=by exact_mod_cast (show 2*s+1≠0 by omega)
   calc
    _=((2*(m:ℂ)+3)*((-1:ℂ)^s*((m+1).choose s:ℂ))-2*((m:ℂ)+1)*((-1:ℂ)^s*(m.choose s:ℂ)))/(2*(s:ℂ)+1):=by simp only [div_eq_mul_inv];ring
    _=_:=by
      apply (div_eq_iff Z).2
      linear_combination -2*(-1:ℂ)^s*E
  _=(-1+1:ℂ)^(m+1):=by rw [add_pow];apply sum_congr rfl;intro s _;simp
  _=0:=by simp
lemma rank2_step_shift(p q j:ℕ):rank2StepCoeff (p+1) (q+1) (j+1)=rank2StepCoeff p q j:=by simp [rank2StepCoeff,Nat.succ_sub_succ_eq_sub]
lemma rank2_coeff_shift(p q m:ℕ):rank2NewtonCoeff (p+1) (q+1) (m+1)=16*((p:ℂ)+1)*((q:ℂ)+1)*rank2NewtonCoeff p q m:=by
 unfold rank2NewtonCoeff
 rw [prod_range_succ']
 have T:(∏j∈range m,rank2StepCoeff (p+1) (q+1) (j+1))=(∏j∈range m,rank2StepCoeff p q j):=by
   apply prod_congr rfl;intro j _;exact rank2_step_shift p q j
 rw [T]
 simp only [rank2StepCoeff,Nat.sub_zero,Nat.cast_add,Nat.cast_one];ring
lemma rank2_energy_shift(p q k:ℕ):rank2Energy (p+1) (q+1) (k+1)=rank2Energy p q k+rank2Energy (p+1) (q+1) 1:=by simp [rank2Energy];ring
def rank2TargetMoment(p q m:ℕ):ℂ:=rank2NewtonCoeff p q m*rank2BetaMoment m
def rank2WeightAlpha(p q:ℕ):ℂ:=4*(p:ℂ)*(q:ℂ)/((2*(p:ℂ)+1)*(2*(q:ℂ)+1))
lemma rank2_target_zero(p q:ℕ):rank2TargetMoment p q 0=1:=by simp [rank2TargetMoment,rank2NewtonCoeff,rank2Beta_zero]
lemma rank2_target_outside(p q m:ℕ)(h:min p q<m):rank2TargetMoment p q m=0:=by
 have Z:rank2StepCoeff p q (min p q)=0:=by
   by_cases h:p≤q
   · simp [rank2StepCoeff,min_eq_left h]
   · simp [rank2StepCoeff,min_eq_right (by omega:q≤p)]
 unfold rank2TargetMoment rank2NewtonCoeff
 rw [Finset.prod_eq_zero (mem_range.mpr h) Z,zero_mul]
theorem rank2_target_recurrence(p q m:ℕ)(hm:m≤min p q):
 rank2TargetMoment (p+1) (q+1) (m+1)=rank2WeightAlpha (p+1) (q+1)*(rank2TargetMoment p q (m+1)+rank2Energy (p+1) (q+1) (m+1)*rank2TargetMoment p q m):=by
 have hp:m≤p:=hm.trans (min_le_left _ _)
 have hq:m≤q:=hm.trans (min_le_right _ _)
 unfold rank2TargetMoment
 rw [rank2_coeff_shift,rank2NewtonCoeff_succ p q m]
 unfold rank2WeightAlpha rank2StepCoeff rank2Energy
 simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sub hp,Nat.cast_sub hq]
 have P:2*((p:ℂ)+1)+1≠0:=by exact_mod_cast (show 2*(p+1)+1≠0 by omega)
 have Q:2*((q:ℂ)+1)+1≠0:=by exact_mod_cast (show 2*(q+1)+1≠0 by omega)
 rw [div_mul_eq_mul_div]
 apply (eq_div_iff (mul_ne_zero P Q)).2
 have E:=rank2Beta_recurrence m
 linear_combination 16*((p:ℂ)+1)*((q:ℂ)+1)*rank2NewtonCoeff p q m*(2*((p:ℂ)+1+(q:ℂ)+1)-2*((m:ℂ)+1)+1)*E
#print axioms rank2Beta_recurrence
#print axioms rank2_target_recurrence
end AdS5CFT4.Protected.TwoLoopBPS
