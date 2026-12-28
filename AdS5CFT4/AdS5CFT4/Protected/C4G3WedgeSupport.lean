import AdS5CFT4.Protected.C4G3ActualSlot
/-! Exhaustive support of the actual C4∧G3∧G3 top-degree
component on the selected angular C4 potential. Each nonzero
partition is indexed exactly by an external subset K and the
single complementary sphere direction i. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
open Finset Complex MixedOne
open scoped Classical

lemma complementary {A B:Slot}(h:Disjoint A B)(hd:A.card+B.card=5):B=Aᶜ:=by
 apply eq_of_subset_of_card_le (subset_compl_iff_disjoint_left.mpr h)
 rw [card_compl]
 simp;omega

lemma disjoint_parts(I J K M P Q:Slot)(h:csSign I J K M P Q≠0):
 Disjoint (join I J) (join K M)∧Disjoint (join I J∪join K M) (join P Q):=by
 constructor
 · by_contra H; exact h (by simp [csSign,rrWedgeSign,H])
 · by_contra H; exact h (by simp [csSign,rrWedgeSign,H])

lemma external_support(B:Field)(Y:Chart→ℂ)(x:ProductChart)(K M:Slot)
 (hB:smoothAt B x.1)(hY:DifferentiableAt ℝ Y x.2)
 (h:externalG B Y x K M≠0): (K.card=3∧M=∅)∨(K.card=2∧M.card=1):=by
 by_contra N
 have A:¬(K.card=3∧M.card=0):=by simpa [card_eq_zero] using (show ¬(K.card=3∧M=∅) from fun a=>N (Or.inl a))
 have D:¬(K.card=2∧M.card=1):=fun a=>N (Or.inr a)
 apply h
 unfold externalG
 rw [potential_read B Y x K M hB hY]
 simp only [splitG,productField,A,D,ite_false,add_zero]

theorem all_support{L:ℝ}(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart)
 (I J K M P Q:Slot)(hB:smoothAt B x.1)(hC:smoothAt C x.1)
 (hY:DifferentiableAt ℝ Y x.2)(hZ:DifferentiableAt ℝ Z x.2)
 (hne:originalSlot L h U Y Z B C x I J K M P Q≠0):
 I=∅∧
 ((K.card=3∧M=∅∧P=Kᶜ∧∃i:Idx,Q={i}∧J=univ.erase i)∨
  (K.card=2∧Q=∅∧P=Kᶜ∧∃i:Idx,M={i}∧J=univ.erase i)):=by
 have S:csSign I J K M P Q≠0:=by intro E;apply hne;simp [originalSlot,E]
 have H:angularC4 L h U x I J≠0:=by intro E;apply hne;simp [originalSlot,E]
 have U1:externalG B Y x K M≠0:=by intro E;apply hne;simp [originalSlot,E]
 have U2:externalG C Z x P Q≠0:=by intro E;apply hne;simp [originalSlot,E]
 have C4:I.card=0∧J.card=4:=by by_contra A;apply H;simp only [angularC4,productField,A,ite_false]
 have HI:I=∅:=card_eq_zero.mp C4.1
 subst I
 refine ⟨rfl,?_⟩
 have ⟨e1,e2⟩:=disjoint_parts ∅ J K M P Q S
 have KP:Disjoint K P:=by simpa using ext_union_disjoint e2
 have JM:Disjoint J M:=int_disjoint e1
 have JQ:Disjoint J Q:=Disjoint.mono_left subset_union_left (int_union_disjoint e2)
 rcases external_support B Y x K M hB hY U1 with ⟨K3,M0⟩|⟨K2,M1⟩
 · rcases external_support C Z x P Q hC hZ U2 with ⟨P3,Q0⟩|⟨P2,Q1⟩
   · subst M;subst Q;exact (S (no_30_30 _ _ _ K3 P3)).elim
   · obtain ⟨i,hi⟩:=card_eq_one.mp Q1
     refine Or.inl ⟨K3,M0,complementary KP (by omega),i,hi,?_⟩
     have E:=complementary JQ (by omega)
     rw [hi] at E
     rw [←compl_compl J,←E]
     ext j;simp [ne_comm]
 · rcases external_support C Z x P Q hC hZ U2 with ⟨P3,Q0⟩|⟨P2,Q1⟩
   · obtain ⟨i,hi⟩:=card_eq_one.mp M1
     refine Or.inr ⟨K2,Q0,complementary KP (by omega),i,hi,?_⟩
     have E:=complementary JM (by omega)
     rw [hi] at E
     rw [←compl_compl J,←E]
     ext j;simp [ne_comm]
   · exact (S (no_21_21 _ _ _ _ _ C4.2 M1 Q1)).elim

#print axioms all_support
end AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
