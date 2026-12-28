import AdS5CFT4.Localization.BubbleFirstScreenFixed

/-! True classification of first-screen stable fixed supports.
There is a unique cut k=0,…,m+1; vertices below it reach the
high framing and vertices at/above it reach the low framing.
No two-way arrow or outgoing J survives the compensated torus. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.BubbleFirstScreen

def cut(m:ℕ)(d:Data)(k:ℕ):Prop:=
    k ≤ m+1 ∧
    (∀i < m,d.a i ≠ 0 ↔ i+1 < k) ∧
    (∀i < m,d.b i ≠ 0 ↔ k ≤ i) ∧
    (d.ih ≠ 0 ↔ 0 < k) ∧ (d.il ≠ 0 ↔ k ≤ m) ∧ d.jh=0 ∧ d.jl=0

theorem prefix_cut(m:ℕ)(d:Data):∃k ≤ m+1,∀i ≤ m,leftReach d i ↔ i < k:=by
  classical
  have E:∃i:ℕ,i=m+1∨¬leftReach d i:=⟨m+1,Or.inl rfl⟩
  let k:=Nat.find E
  have K:k ≤ m+1:=Nat.find_min' E (Or.inl rfl)
  refine ⟨k,K,?_⟩
  intro i I
  constructor
  · intro L
    by_contra! F
    have J:=left_mono F L
    rcases Nat.find_spec E with G|G
    · dsimp [k] at F;omega
    · exact G J
  · intro L
    have J:=Nat.find_min E L
    tauto

theorem necessary_cut(m:ℕ)(d:Data)(S:stable m d)(F:fixed m d):∃k,cut m d k:=by
  obtain ⟨g,G,C⟩:=F 2 (genericColor m) (by norm_num) (pow_ne_zero _ (by norm_num))
  obtain ⟨k,K,L⟩:=prefix_cut m d
  have RR(i:ℕ)(I:i ≤ m):rightReach m d i ↔ k ≤ i:=by
    constructor
    · intro R
      by_contra! E
      exact disjoint_roots C I ((L i I).2 E) R
    · intro E
      rcases S i I with S1|S1
      · exact False.elim ((not_lt_of_ge E) ((L i I).1 S1))
      · exact S1
  have AA(i:ℕ)(I:i < m):d.a i ≠ 0 ↔ i+1 < k:=by
    constructor
    · intro A
      rcases S i I.le with P|P
      · exact (L (i+1) (by omega)).1 (left_step P A)
      · exact False.elim ((P.2 i le_rfl I) ((no_reverse C G i I).resolve_left A))
    · intro H
      have P: leftReach d (i+1):=(L _ (by omega)).2 H
      exact P.2 i (by omega)
  have BB(i:ℕ)(I:i < m):d.b i ≠ 0 ↔ k ≤ i:=by
    constructor
    · intro B
      rcases S (i+1) (by omega) with P|P
      · exact False.elim ((P.2 i (by omega)) ((no_reverse C G i I).resolve_right B))
      · exact (RR i I.le).1 (right_step P B)
    · intro E
      exact ((RR i I.le).2 E).2 i le_rfl I
  have IH:d.ih ≠ 0 ↔ 0 < k:=by
    rw [←L 0 (by omega)]
    constructor
    · intro IH;exact ⟨IH,fun j J=>False.elim (by omega)⟩
    · exact fun L=>L.1
  have IL:d.il ≠ 0 ↔ k ≤ m:=by
    rw [←RR m le_rfl]
    constructor
    · intro IL;exact ⟨IL,fun j J M=>False.elim (by omega)⟩
    · exact fun R=>R.1
  exact ⟨k,K,AA,BB,IH,IL,no_jh C S,no_jl C S⟩

theorem cut_stable {m:ℕ}{d:Data}{k:ℕ}(C:cut m d k):stable m d:=by
  rcases C with ⟨K,A,B,IH,IL,JH,JL⟩
  intro i I
  by_cases H:i < k
  · left
    exact ⟨IH.2 (by omega),fun j J=>(A j (J.trans_le I)).2 (by omega)⟩
  · right
    exact ⟨IL.2 (by omega),fun j J M=>(B j M).2 (by omega)⟩

theorem cut_unique {m:ℕ}{d:Data}{k l:ℕ}(K:cut m d k)(L:cut m d l):k=l:=by
  rcases K with ⟨K,A,B,IH,IL,JH,JL⟩
  rcases L with ⟨L,A',B',IH',IL',JH',JL'⟩
  by_contra E
  rcases lt_or_gt_of_ne E with H|H
  · by_cases J:k=m
    · have G:l=m+1:=by omega
      have U:d.il ≠ 0:=IL.2 (by omega)
      exact (show ¬l ≤ m by omega) (IL'.1 U)
    · have J':k < m:=by omega
      exact (not_le_of_gt H) ((B' k J').1 ((B k J').2 le_rfl))
  · by_cases J:l=m
    · have G:k=m+1:=by omega
      have U:d.il ≠ 0:=IL'.2 (by omega)
      exact (show ¬k ≤ m by omega) (IL.1 U)
    · have J':l < m:=by omega
      exact (not_le_of_gt H) ((B l J').1 ((B' l J').2 le_rfl))

def seed(m k:ℕ):Data:=
  ⟨fun i=>if i+1 < k then 1 else 0,fun i=>if k ≤ i then 1 else 0,
    if 0 < k then 1 else 0,if k ≤ m then 1 else 0,0,0⟩

theorem seed_cut(m k:ℕ)(K:k ≤ m+1):cut m (seed m k) k:=by
  refine ⟨K,?_,?_,?_,?_,rfl,rfl⟩
  · intro i I;by_cases H:i+1 < k <;> simp [seed,H]
  · intro i I;by_cases H:k ≤ i <;> simp [seed,H]
  · by_cases H:0 < k <;> simp [seed,H]
  · by_cases H:k ≤ m <;> simp [seed,H]

theorem cut_flat {m:ℕ}{d:Data}{k:ℕ}(C:cut m d k):
    arrowsA m d*arrowsB m d-arrowsB m d*arrowsA m d+frameI m d*frameJ m d=0:=by
  rcases C with ⟨K,A,B,IH,IL,JH,JL⟩
  apply no_reverse_flat _ _ _ _ ((actual_shape _ _ _ _).1 (actual_reduced m d))
  · ext a i;simp [frameJ,JH,JL]
  · intro i j
    by_cases H:i.val=j.val+1
    · have J:j.val < m:=by have:=i.isLt;omega
      by_cases L:j.val+1 < k
      · right
        have E:d.b j.val=0:=by by_contra! E;have: k ≤ j.val:=(B j.val J).1 E;omega
        simp [arrowsB,H,E]
      · left
        have E:d.a j.val=0:=by by_contra! E;exact L ((A j.val J).1 E)
        simp [arrowsA,H,E]
    · left;simp [arrowsA,H]

#print axioms necessary_cut
#print axioms seed_cut
#print axioms cut_flat
end AdS5CFT4.Localization.BubbleFirstScreen
end
