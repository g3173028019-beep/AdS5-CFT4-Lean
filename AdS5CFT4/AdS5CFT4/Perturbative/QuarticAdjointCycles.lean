import AdS5CFT4.Perturbative.QuarticAdjointNetwork

/-! # Color ribbon contractions give an actual counting problem

After summing the intervening matrix-unit color indices, the remaining
labels are constant along each cycle of the composite routing. Count
these actual labelings by an explicit bijection with one free color
for each least orbit representative.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.QuarticAdjoint
open Finset AdjointBox
open scoped BigOperators
variable {N : ℕ}

def route (f : Slot → Slot) (i : Color N) : Color N := fun a=>i (f a)

theorem network_indicator (f : Slot → Slot) (i j : Color N) :
    network f i j=if j=route f i then 1 else 0 := by
  by_cases h:j=route f i
  · subst j; simp [network,route,delta]
  · rw [if_neg h]
    have H : ∃ a,j a≠i (f a) := by
      by_contra! E
      exact h (funext E)
    obtain ⟨a,ha⟩:=H
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [delta,ha])

def pairSum (f g : Slot→Slot) (N : ℕ) : ℂ :=
  ∑ i : Color N,∑ j : Color N,network f i j*network g j i

theorem network_pair (f g : Slot→Slot) (N : ℕ) :
    pairSum f g N =
      (Fintype.card {i : Color N // ∀ a,i a=i (f (g a))}:ℂ) := by
  unfold pairSum
  simp_rw [network_indicator,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq']
  have E (i : Color N) : (i=route g (route f i))↔∀ a,i a=i (f (g a)) := by
    simp [funext_iff,route]
  simp_rw [E]
  rw [← Finset.sum_filter]
  simp [Fintype.card_subtype]

def rep (f : Slot→Slot) (a : Slot) := min a (min (f a) (min (f (f a)) (f (f (f a)))))

theorem rep_choice (f : Slot→Slot) (a : Slot) :
    rep f a=a ∨ rep f a=f a ∨ rep f a=f (f a) ∨ rep f a=f (f (f a)) := by
  unfold rep
  rcases min_choice a (min (f a) (min (f (f a)) (f (f (f a))))) with H|H
  · exact Or.inl H
  · rw [H]
    rcases min_choice (f a) (min (f (f a)) (f (f (f a)))) with K|K
    · exact Or.inr (Or.inl K)
    · simp only [K]
      exact Or.inr (Or.inr (min_choice _ _))

theorem rep_idem {f : Slot→Slot} (H : ∀ a,rep f (f a)=rep f a) (a : Slot) :
    rep f (rep f a)=rep f a := by
  rcases rep_choice f a with E|E|E|E
  · exact congrArg (rep f) E
  · exact (congrArg (rep f) E).trans (H a)
  · exact (congrArg (rep f) E).trans ((H (f a)).trans (H a))
  · exact (congrArg (rep f) E).trans ((H (f (f a))).trans ((H (f a)).trans (H a)))

theorem fixed_rep {f : Slot→Slot} (i : Color N) (H : ∀ a,i a=i (f a)) (a : Slot) :
    i (rep f a)=i a := by
  rcases rep_choice f a with E|E|E|E
  · rw [E]
  · rw [E,←H a]
  · rw [E,←H (f a),←H a]
  · rw [E,←H (f (f a)),←H (f a),←H a]

abbrev Roots (f : Slot→Slot) := {a : Slot // rep f a=a}

def fixedEquiv (f : Slot→Slot) (N : ℕ) (H : ∀ a,rep f (f a)=rep f a) :
    {i : Color N // ∀ a,i a=i (f a)} ≃ (Roots f → Fin N) where
  toFun i a := i.1 a.1
  invFun c := ⟨fun a=>c ⟨rep f a,rep_idem H a⟩,by
    intro a
    apply congrArg c
    apply Subtype.ext
    exact (H a).symm⟩
  left_inv i := Subtype.ext (funext (fixed_rep i.1 i.2))
  right_inv c := funext (fun a=>congrArg c (Subtype.ext a.2))

def nCycles (f : Slot→Slot) : ℕ :=
  (Finset.univ.filter (fun a : Slot=>rep f a=a)).card

theorem pair_color_power (f g : Slot→Slot) (N : ℕ)
    (H : ∀ a,rep (f∘g) ((f∘g) a)=rep (f∘g) a) :
    pairSum f g N=(N:ℂ)^(nCycles (f∘g)) := by
  rw [network_pair]
  have E:=Fintype.card_congr (fixedEquiv (f∘g) N H)
  change Fintype.card {i : Color N // ∀ a,i a=i (f (g a))}=Fintype.card (Roots (f∘g)→Fin N) at E
  rw [E]
  simp [nCycles,Fintype.card_fun,Fintype.card_subtype]

#print axioms pair_color_power
end AdS5CFT4.Perturbative.QuarticAdjoint
