import AdS5CFT4.Protected.BKSRankTwoMomentRecurrence
import AdS5CFT4.Protected.BKSRankTwoNewtonEigen
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset
open scoped Classical BigOperators
def rank2ClosedLayer:ℕ→ℕ→ℕ→ℂ
 | 0,p,q =>1-rank2WeightAlpha p q
 | k+1,p,q =>rank2WeightAlpha p q*rank2ClosedLayer k (p-1) (q-1)
def rank2ClosedWeight(p q k:ℕ):ℂ:=rank2ClosedLayer k p q
lemma rank2_closed_zero(p q:ℕ):rank2ClosedWeight p q 0=1-rank2WeightAlpha p q:=rfl
lemma rank2_closed_succ(p q k:ℕ):rank2ClosedWeight (p+1) (q+1) (k+1)=rank2WeightAlpha (p+1) (q+1)*rank2ClosedWeight p q k:=by simp [rank2ClosedWeight,rank2ClosedLayer]
theorem rank2_closed_sum(p q:ℕ):(∑k∈range (min p q+1),rank2ClosedWeight p q k)=1:=by
 induction p generalizing q with
 |zero=>simp [rank2ClosedWeight,rank2ClosedLayer,rank2WeightAlpha]
 |succ p ih=>
   cases q with
   |zero=>simp [rank2ClosedWeight,rank2ClosedLayer,rank2WeightAlpha]
   |succ q=>
     rw [show min (p+1) (q+1)=min p q+1 by omega,sum_range_succ']
     simp_rw [rank2_closed_succ,←mul_sum,ih q,rank2_closed_zero]
     ring
lemma rank2_factor_zero(p q m k:ℕ)(h:k<m):rank2NewtonFactor p q m k=0:=by
 unfold rank2NewtonFactor
 exact Finset.prod_eq_zero (mem_range.mpr h) (sub_self _)
lemma rank2_factor_shift(p q m k:ℕ):rank2NewtonFactor (p+1) (q+1) (m+1) (k+1)=rank2NewtonFactor p q (m+1) k+rank2Energy (p+1) (q+1) (m+1)*rank2NewtonFactor p q m k:=by
 have T(j:ℕ):rank2Energy (p+1) (q+1) (k+1)-rank2Energy (p+1) (q+1) (j+1)=rank2Energy p q k-rank2Energy p q j:=by rw [rank2_energy_shift p q k,rank2_energy_shift p q j];ring
 have E:rank2NewtonFactor (p+1) (q+1) (m+1) (k+1)=rank2NewtonFactor p q m k*(rank2Energy p q k+rank2Energy (p+1) (q+1) 1):=by
   unfold rank2NewtonFactor
   rw [prod_range_succ']
   simp_rw [T]
   rw [rank2_energy_shift p q k]
   simp [rank2Energy]
 rw [E,rank2NewtonFactor_succ,rank2_energy_shift p q m];ring
def rank2PredMoment(p q m:ℕ):ℂ:=∑k∈range (min p q+1),rank2ClosedWeight p q k*rank2NewtonFactor p q m k
lemma rank2_pred_zero(p q:ℕ):rank2PredMoment p q 0=1:=by simp [rank2PredMoment,rank2NewtonFactor,rank2_closed_sum]
lemma rank2_pred_outside(p q m:ℕ)(h:min p q<m):rank2PredMoment p q m=0:=by unfold rank2PredMoment;apply sum_eq_zero;intro k hk;rw [rank2_factor_zero p q m k (by have:=mem_range.mp hk;omega),mul_zero]
lemma rank2_pred_succ(p q m:ℕ):rank2PredMoment (p+1) (q+1) (m+1)=rank2WeightAlpha (p+1) (q+1)*(rank2PredMoment p q (m+1)+rank2Energy (p+1) (q+1) (m+1)*rank2PredMoment p q m):=by
 unfold rank2PredMoment
 rw [show min (p+1) (q+1)=min p q+1 by omega,sum_range_succ',rank2_factor_zero _ _ _ 0 (Nat.zero_lt_succ _),mul_zero,add_zero]
 calc
  _=∑k∈range (min p q+1),rank2WeightAlpha (p+1) (q+1)*(rank2ClosedWeight p q k*rank2NewtonFactor p q (m+1) k+rank2Energy (p+1) (q+1) (m+1)*(rank2ClosedWeight p q k*rank2NewtonFactor p q m k)):=by
   apply sum_congr rfl;intro k _;rw [rank2_closed_succ,rank2_factor_shift];ring
  _=_:=by rw [←mul_sum,sum_add_distrib,←mul_sum]
theorem rank2_pred_target_eq(p q m:ℕ):rank2PredMoment p q m=rank2TargetMoment p q m:=by
 induction p generalizing q m with
 |zero=>
   by_cases h:m=0
   · subst m;rw [rank2_pred_zero,rank2_target_zero]
   · have H:min 0 q<m:=by omega
     rw [rank2_pred_outside _ _ _ H,rank2_target_outside _ _ _ H]
 |succ p ih=>
   cases q with
   |zero=>
     by_cases h:m=0
     · subst m;rw [rank2_pred_zero,rank2_target_zero]
     · have H:min (p+1) 0<m:=by omega
       rw [rank2_pred_outside _ _ _ H,rank2_target_outside _ _ _ H]
   |succ q=>
     cases m with
     |zero=>rw [rank2_pred_zero,rank2_target_zero]
     |succ m=>
       by_cases h:m≤min p q
       · rw [rank2_pred_succ,ih q (m+1),ih q m,rank2_target_recurrence p q m h]
       · have H:min (p+1) (q+1)<m+1:=by omega
         rw [rank2_pred_outside _ _ _ H,rank2_target_outside _ _ _ H]
#print axioms rank2_closed_sum
#print axioms rank2_factor_shift
#print axioms rank2_pred_target_eq
end AdS5CFT4.Protected.TwoLoopBPS
