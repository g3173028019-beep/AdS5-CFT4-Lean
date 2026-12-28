import AdS5CFT4.Protected.IIBMixedVectorTopological
import AdS5CFT4.Protected.IIBThreeFormSphereDiff
/-! Actual oriented ten-dimensional exterior product for the
selected fluctuating C4 of bidegree (0,4) and two external G3
modes, whose only nonzero bidegrees are (3,0) and (2,1).
Relative minus sign comes from the angular one-form crossing
three external differentials, not a fitted KK cubic. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
open Finset Complex MixedOne
open scoped Classical
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem sign_30_21 :
 ∀(K:Slot)(i:Idx),K.card=3→
 csSign ∅ ((univ:Slot).erase i) K ∅ Kᶜ {i}=sort5 K Kᶜ*signS ({i}:Slot):=by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem sign_21_30 :
 ∀(K:Slot)(i:Idx),K.card=2→
 csSign ∅ ((univ:Slot).erase i) K {i} Kᶜ ∅= -(sort5 K Kᶜ*signS ({i}:Slot)):=by decide +kernel
lemma ssign_square:∀i:Idx,signS ({i}:Slot)*signS ({i}:Slot)=1:=by decide +kernel

lemma no_external_C4(I J K M P Q:Slot)(hI:I.card=4)(hK:K.card=2∨K.card=3)(hP:P.card=2∨P.card=3):
 csSign I J K M P Q=0:=ext_overlap I J K M P Q hI (by omega) (by omega)

lemma no_21_21(J K M P Q:Slot)(hJ:J.card=4)(hM:M.card=1)(hQ:Q.card=1):
 csSign ∅ J K M P Q=0:=int_overlap ∅ J K M P Q hJ (by omega) (by omega)

lemma no_30_30(J K P:Slot)(hK:K.card=3)(hP:P.card=3):
 csSign ∅ J K ∅ P ∅=0:=by
 unfold csSign rrWedgeSign
 by_cases H:Disjoint (join K ∅) (join P ∅)
 · have A:=ext_disjoint H
   have D:(K∪P).card≤5:=by simpa using card_le_univ (K∪P)
   rw [card_union_of_disjoint A] at D
   omega
 · by_cases G:Disjoint (join ∅ J) (join K ∅)
   · have N:¬Disjoint (join ∅ J ∪ join K ∅) (join P ∅):=by
      intro E
      apply H
      exact Disjoint.mono_left (subset_union_right) E
     simp [G,N]
   · simp [G]

#print axioms sign_30_21
#print axioms sign_21_30
#print axioms no_30_30
end AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
