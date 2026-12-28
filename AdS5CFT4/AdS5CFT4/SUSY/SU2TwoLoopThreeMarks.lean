import AdS5CFT4.SUSY.SU2TwoLoopAllMarkedSource
/-! Actual triple marks on arbitrary-length words: each of the
three *distinct positions* is replaced by its own symbolic
matrix-unit label. The marked words admit a decomposition
into four ordinary field lists and exactly three marks,
including empty gaps. The marker order is a literal
permutation of 0,1,2. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2TwoLoop
open Finset
open scoped Classical

def markers {K:ℕ}:List (MarkToken K)→List (Fin 3)
  | []=>[]
  | .inl _::w=>markers w
  | .inr a::w=>a::markers w

lemma marker_count {K:ℕ}(w:List (MarkToken K))(r:Fin 3):
    (markers w).count r=w.count (Sum.inr r):=by
  induction w with
  | nil=>rfl
  | cons t w IH=>
    cases t with
    | inl a=>simp [markers,IH]
    | inr a=>
      by_cases H:a=r
      · subst a;simp [markers,IH]
      · rw [markers,List.count_cons_of_ne H]
        have J:(Sum.inr a:MarkToken K)≠Sum.inr r:=by intro E;exact H (Sum.inr.inj E)
        rw [List.count_cons_of_ne J,IH]

lemma triple_mark_location {K n:ℕ}(w:Fin n→Fin K)(i j k:Fin n)
    (I:i≠j)(J:i≠k)(L:j≠k)(r:Fin 3)(t:Fin n):
    tripleMarked w i j k t=Sum.inr r↔t=(![i,j,k]:Fin 3→Fin n) r:=by
  fin_cases r <;>by_cases A:t=i <;>by_cases B:t=j <;>by_cases C:t=k <;>
    simp [tripleMarked,mark,fieldSlots,A,B,C,I,J,L] at * <;> assumption

theorem triple_marker_permutation {K n:ℕ}(w:Fin n→Fin K)(i j k:Fin n)
    (I:i≠j)(J:i≠k)(L:j≠k):
    (markers (List.ofFn (tripleMarked w i j k))).Perm ([0,1,2]:List (Fin 3)):=by
  apply List.perm_iff_count.mpr
  intro r
  rw [marker_count,List.count_eq_countP,List.countP_ofFn]
  have E:(univ.filter (fun t:Fin n=>tripleMarked w i j k t==Sum.inr r))=
      {(![i,j,k]:Fin 3→Fin n) r}:=by
    ext t
    simp [triple_mark_location w i j k I J L r t]
  rw [E,card_singleton]
  fin_cases r <;>decide

lemma empty_mark_fields {K:ℕ}(w:List (MarkToken K))(H:markers w=[]):
    ∃g:List (Fin K),w=g.map Sum.inl :=by
  induction w with
  | nil=>exact ⟨[],rfl⟩
  | cons t w IH=>
    cases t with
    | inl b=>
      obtain ⟨g,R⟩:=IH H
      exact ⟨b::g,by simp [R]⟩
    | inr b=>simp [markers] at H

lemma first_mark_split {K:ℕ}(w:List (MarkToken K))(a:Fin 3)(tail:List (Fin 3))
    (H:markers w=a::tail):
    ∃g:List (Fin K),∃v:List (MarkToken K),
      w=g.map Sum.inl++(Sum.inr a::v) ∧ markers v=tail:=by
  induction w with
  | nil=>simp [markers] at H
  | cons t w IH=>
    cases t with
    | inl b=>
      obtain ⟨g,v,E,F⟩:=IH H
      exact ⟨b::g,v,by simp [E],F⟩
    | inr b=>
      have E:b=a∧markers w=tail:=List.cons.inj H
      exact ⟨[],w,by simp [E.1],E.2⟩

theorem three_mark_decompose {K:ℕ}(w:List (MarkToken K))
    (H:(markers w).Perm ([0,1,2]:List (Fin 3))):
    ∃(g0 g1 g2 g3:List (Fin K))(a b c:Fin 3),
      ([a,b,c]:List (Fin 3)).Perm [0,1,2] ∧
      w=g0.map Sum.inl++[Sum.inr a]++g1.map Sum.inl++[Sum.inr b]++
        g2.map Sum.inl++[Sum.inr c]++g3.map Sum.inl :=by
  obtain ⟨a,b,c,E⟩:=List.length_eq_three.mp (by simpa using H.length_eq)
  obtain ⟨g0,w0,R0,M0⟩:=first_mark_split w a [b,c] E
  obtain ⟨g1,w1,R1,M1⟩:=first_mark_split w0 b [c] M0
  obtain ⟨g2,w2,R2,M2⟩:=first_mark_split w1 c [] M1
  obtain ⟨g3,R3⟩:=empty_mark_fields w2 M2
  refine ⟨g0,g1,g2,g3,a,b,c,?_,?_⟩
  · simpa only [E] using H
  · rw [R0,R1,R2,R3]
    simp [List.append_assoc]

#print axioms triple_marker_permutation
#print axioms three_mark_decompose
end AdS5CFT4.SUSY.SU2TwoLoop
