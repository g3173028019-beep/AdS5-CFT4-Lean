import AdS5CFT4.Protected.SO6SingletMixedCut
/-! The physical same-flavor cuts of the two real length-four singlets.
Adjacent cuts have the full color-loop N and one split trace. Opposite
cuts give two traces; singleton pieces vanish only in the actual SU
evaluation. Coincident flavor labels are retained in every sum. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def adjVal(φ:P ι→+*ℂ)(u:F):ℂ:=
 ∑q:F,(φ (T q q)*φ (T u u)+(Fintype.card ι:ℂ)*φ (blocked q u))
def oppVal(φ:P ι→+*ℂ)(u:F):ℂ:=∑q:F,φ (T q u)^2

lemma trace_pair_word(s t:F):((field s*field t:PM ι).trace)=T s t:=by simp [T,tr,word]
lemma trace_block_word(s t:F):
 (field s*(field t*field t)*field s:PM ι).trace=blocked s t:=by
 unfold blocked tr word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 have H:=trace_cyc4 (field (ι:=ι) s) (field s) (field t) (field t)
 simp only [Matrix.mul_assoc] at H ⊢
 exact H.symm

lemma mixedCut_unequal(s t:F)(H:s≠t)(V W:PM ι):mixedCut s t V W=0:=by simp [mixedCut,H]

lemma adj_cut_read(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t u:F):
 φ (mixedCut s t 1 (field u*field u))=(if s=t then adjVal φ u else 0):=by
 by_cases H:s=t
 · rw [mixedCut,if_pos H,if_pos H,adjVal,map_neg,map_sum,←Finset.sum_neg_distrib]
   change (∑q:F,-φ (mixSew (field q) 1 (field u*field u)))=
     ∑q:F,(φ (T q q)*φ (T u u)+(Fintype.card ι:ℂ)*φ (blocked q u))
   apply Finset.sum_congr rfl
   intro q _
   simp only [mixSew,mul_one,map_sub,map_mul,map_ofNat,T₀,zero_mul,
     Matrix.trace_one,map_natCast,trace_pair_word,trace_block_word]
   ring
 · simp [mixedCut,H]

lemma opp_cut_read(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t u:F):
 φ (mixedCut s t (field u) (field u))=(if s=t then -2*oppVal φ u else 0):=by
 by_cases H:s=t
 · rw [mixedCut,if_pos H,if_pos H,oppVal,map_neg,map_sum,←Finset.sum_neg_distrib]
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro q _
   simp only [mixSew,map_sub,map_mul,map_ofNat,T₀,zero_mul,mul_zero,sub_zero,trace_pair_word]
   ring
 · simp [mixedCut,H]

theorem mixed_blocked(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t:F):
 φ (scalarLengthTwoOperator (blocked s t))=
 adjVal φ t+adjVal φ s+(if s=t then 2*adjVal φ s-4*oppVal φ s else 0):=by
 change φ (scalarLengthTwoOperator (tr [s,s,t,t]))=_
 rw [actual_mixed_trace4]
 by_cases H:s=t
 · subst t
   simp only [map_add,adj_cut_read φ T₀,opp_cut_read φ T₀,ite_true]
   ring
 · have J:t≠s:=Ne.symm H
   simp only [map_add,adj_cut_read φ T₀,ite_true,ite_false,H,
     mixedCut_unequal _ _ H,mixedCut_unequal _ _ J,map_zero,zero_add,add_zero]

theorem mixed_alternating(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t:F):
 φ (scalarLengthTwoOperator (alternating s t))=
 -2*(oppVal φ s+oppVal φ t)+(if s=t then 4*adjVal φ s else 0):=by
 change φ (scalarLengthTwoOperator (tr [s,t,s,t]))=_
 rw [actual_mixed_trace4]
 by_cases H:s=t
 · subst t
   simp only [map_add,adj_cut_read φ T₀,opp_cut_read φ T₀,ite_true]
   ring
 · have J:t≠s:=Ne.symm H
   simp only [map_add,opp_cut_read φ T₀,ite_true,ite_false,H,
     mixedCut_unequal _ _ H,mixedCut_unequal _ _ J,map_zero,zero_add,add_zero]
   ring

#print axioms mixed_blocked
#print axioms mixed_alternating
end AdS5CFT4.Protected.SixSinglet
