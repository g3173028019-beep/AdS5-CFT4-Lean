import AdS5CFT4.Protected.BKSRankTwoMeasuredWeights
import AdS5CFT4.Protected.BKSRankTwoClosedWeightMoments
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset MvPolynomial
open scoped Classical BigOperators
lemma rank2_factor_diag_ne(p q:ℕ)(i:Fin (min p q+1)):rank2NewtonFactor p q i i≠0:=by
 unfold rank2NewtonFactor
 apply Finset.prod_ne_zero_iff.mpr
 intro j hj
 have H:j < i.val:=mem_range.mp hj
 let v:Fin (min p q+1):=⟨j,lt_trans H i.isLt⟩
 apply sub_ne_zero.mpr
 intro E
 have T:i=v:=rank2_energy_inj p q E
 have N:i.val=j:=congrArg Fin.val T
 omega
theorem rank2_weights_unique(p q:ℕ)(w z:Fin (min p q+1)→ℂ)(h:∀m≤min p q,(∑i,w i*rank2NewtonFactor p q m i)=(∑i,z i*rank2NewtonFactor p q m i)):w=z:=by
 classical
 funext i
 by_contra hi
 let s:Finset (Fin (min p q+1)):=univ.filter (fun j=>w j≠z j)
 have ne:s.Nonempty:=⟨i,by simp [s,hi]⟩
 let k:=s.max' ne
 have hk:k∈s:=Finset.max'_mem s ne
 have K:w k≠z k:=(mem_filter.mp hk).2
 have E:=h k.val (by have:=k.isLt;omega)
 have T:(∑j,(w j-z j)*rank2NewtonFactor p q k j)=0:=by simp_rw [sub_mul,sum_sub_distrib,E,sub_self]
 rw [sum_eq_single k] at T
 · exact K (sub_eq_zero.mp ((mul_eq_zero.mp T).resolve_right (rank2_factor_diag_ne p q k)))
 · intro j _ hjk
   by_cases L:j<k
   · rw [rank2_factor_zero p q k j L,mul_zero]
   · have R:k<j:=lt_of_le_of_ne (le_of_not_gt L) hjk.symm
     have D:w j=z j:=by
       by_contra N
       have Q:j∈s:=by simp [s,N]
       have U:j≤k:=Finset.le_max' s j Q
       exact (not_lt_of_ge U) R
     rw [D,sub_self,zero_mul]
 · simp
theorem actual_rank2_source_weight_closed(p q:ℕ)(c:Fin (min p q+1)→ℂ)(h:invPull 2 (rank2Source p q)=∑i,C (c i)*rank2Tower p q 0 i):rank2SourceWeight p q c=fun i:Fin (min p q+1)=>rank2ClosedWeight p q i.val:=by
 apply rank2_weights_unique p q
 intro m hm
 rw [actual_rank2_weight_moments p q m hm c h,Fin.sum_univ_eq_sum_range (fun k:ℕ=>rank2ClosedWeight p q k*rank2NewtonFactor p q m k)]
 exact (rank2_pred_target_eq p q m).symm
lemma rank2_closed_weight_zero(p q:ℕ):rank2ClosedWeight p q 0=(2*((p:ℂ)+(q:ℂ))+1)/((2*(p:ℂ)+1)*(2*(q:ℂ)+1)):=by
 rw [rank2_closed_zero,rank2WeightAlpha]
 have P:2*(p:ℂ)+1≠0:=by exact_mod_cast (show 2*p+1≠0 by omega)
 have Q:2*(q:ℂ)+1≠0:=by exact_mod_cast (show 2*q+1≠0 by omega)
 calc
  _=((2*(p:ℂ)+1)*(2*(q:ℂ)+1)-4*(p:ℂ)*(q:ℂ))/((2*(p:ℂ)+1)*(2*(q:ℂ)+1)):=by rw [sub_div,div_self (mul_ne_zero P Q)]
  _=_:=by congr 1;ring
theorem actual_rank2_closed_source_packet(p q:ℕ):∃c:Fin (min p q+1)→ℂ,invPull 2 (rank2Source p q)=∑i,C (c i)*rank2Tower p q 0 i ∧ rank2SourceWeight p q c=fun i:Fin (min p q+1)=>rank2ClosedWeight p q i.val:=by
 obtain ⟨c,h⟩:=actual_rank2_source_expansion p q
 exact ⟨c,h,actual_rank2_source_weight_closed p q c h⟩
#print axioms rank2_weights_unique
#print axioms actual_rank2_source_weight_closed
#print axioms actual_rank2_closed_source_packet
end AdS5CFT4.Protected.TwoLoopBPS
