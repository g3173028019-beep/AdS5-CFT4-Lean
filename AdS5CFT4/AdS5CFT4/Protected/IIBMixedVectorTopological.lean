import AdS5CFT4.Protected.IIBMixedOneFormProduct
/-! In a local RR gauge with C4 purely external plus purely
internal, the mixed G3 mode has no C4∧G∧conjG quadratic term.
This follows from the actual ten-dimensional wedge support,
not simply from vanishing of an assumed effective CS coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open Finset Complex AdS5CFT4.Moduli.IIB
open scoped BigOperators ComplexConjugate
lemma ext_disjoint{I J K M:Slot}(h:Disjoint (join I J) (join K M)):Disjoint I K:=by
 rw [Finset.disjoint_left] at h ⊢
 intro i hi hk
 exact h (a:=embA i) (by simp [join,hi]) (by simp [join,hk])
lemma int_disjoint{I J K M:Slot}(h:Disjoint (join I J) (join K M)):Disjoint J M:=by
 rw [Finset.disjoint_left] at h ⊢
 intro i hi hk
 exact h (a:=embS i) (by simp [join,hi]) (by simp [join,hk])
lemma ext_union_disjoint{I J K M P Q:Slot}
 (h:Disjoint (join I J∪join K M) (join P Q)):Disjoint (I∪K) P:=by
 rw [Finset.disjoint_left] at h ⊢
 intro i hi hp
 obtain hi|hi:=mem_union.mp hi
 · exact h (a:=embA i) (by simp [join,hi]) (by simp [join,hp])
 · exact h (a:=embA i) (by simp [join,hi]) (by simp [join,hp])
lemma int_union_disjoint{I J K M P Q:Slot}
 (h:Disjoint (join I J∪join K M) (join P Q)):Disjoint (J∪M) Q:=by
 rw [Finset.disjoint_left] at h ⊢
 intro i hi hp
 obtain hi|hi:=mem_union.mp hi
 · exact h (a:=embS i) (by simp [join,hi]) (by simp [join,hp])
 · exact h (a:=embS i) (by simp [join,hi]) (by simp [join,hp])
def csSign(I J K M P Q:Slot):ℤ:=
 rrWedgeSign (join I J) (join K M)*rrWedgeSign (join I J∪join K M) (join P Q)
lemma ext_overlap(I J K M P Q:Slot)(hI:I.card=4)(hK:0<K.card)(hP:0<P.card):
 csSign I J K M P Q=0:=by
 unfold csSign rrWedgeSign
 by_cases H:Disjoint (join I J) (join K M)
 · by_cases E:Disjoint (join I J∪join K M) (join P Q)
   · have A:=ext_disjoint H
     have B:=ext_union_disjoint E
     have D:((I∪K)∪P).card≤5:=by simpa using (card_le_univ ((I∪K)∪P))
     rw [card_union_of_disjoint B,card_union_of_disjoint A] at D
     omega
   · simp [E]
 · simp [H]
lemma int_overlap(I J K M P Q:Slot)(hJ:J.card=4)(hM:0<M.card)(hQ:0<Q.card):
 csSign I J K M P Q=0:=by
 unfold csSign rrWedgeSign
 by_cases H:Disjoint (join I J) (join K M)
 · by_cases E:Disjoint (join I J∪join K M) (join P Q)
   · have A:=int_disjoint H
     have B:=int_union_disjoint E
     have D:((J∪M)∪Q).card≤5:=by simpa using (card_le_univ ((J∪M)∪Q))
     rw [card_union_of_disjoint B,card_union_of_disjoint A] at D
     omega
   · simp [E]
 · simp [H]
lemma support_pos(A W:Field)(x:ProductChart)(I J:Slot)(h:mixedG A W x I J≠0):
 0<I.card∧0<J.card:=by
 have E:(I.card=2∧J.card=1)∨(I.card=1∧J.card=2):=by
   by_contra N;apply h
   unfold mixedG productField
   have H1:¬(I.card=2∧J.card=1):=fun e=>N (Or.inl e)
   have H2:¬(I.card=1∧J.card=2):=fun e=>N (Or.inr e)
   simp [H1,H2]
 rcases E with e|e <;>omega
theorem physical_CS_zero(A W:Field)(x:ProductChart)(I J K M P Q:Slot)
 (hC:I.card=4∨J.card=4):
 (csSign I J K M P Q:ℂ)*mixedG A W x K M*conj (mixedG A W x P Q)=0:=by
 by_cases H:mixedG A W x K M=0
 · simp [H]
 by_cases E:mixedG A W x P Q=0
 · simp [E]
 have ⟨HK,HM⟩:=support_pos A W x K M H
 have ⟨HP,HQ⟩:=support_pos A W x P Q E
 rcases hC with hC|hC
 · rw [ext_overlap I J K M P Q hC HK HP];simp
 · rw [int_overlap I J K M P Q hC HM HQ];simp
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.physical_CS_zero
