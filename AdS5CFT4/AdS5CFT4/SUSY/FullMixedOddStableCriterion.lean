import AdS5CFT4.SUSY.FullMixedOddCleanBasis
import AdS5CFT4.SUSY.FullMixedOrbitLine
/-! Complete survival criterion for an all-fermionic trace
graph at stable finite rank. No fixed cycles (tracelessness)
and no odd-sign graph automorphism are necessary and
sufficient. Sufficiency measures a nonzero literal exterior
basis coefficient in the clean color inventory. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Equiv.Perm
open scoped Classical BigOperators

def AllEvenAut {L m:ℕ}(b:Fin m→Fin L)(ρ:Equiv.Perm (Fin m)):Prop:=
  ∀τ:Equiv.Perm (Fin m),b ∘ τ = b → reorderTrace ρ τ = ρ → sign τ = 1

lemma matching_odd_automorphism {K L N m:ℕ}(h:m≤N)(b:Fin m→Fin L)(ρ ν:Equiv.Perm (Fin m))
    (H:matchingInventory h (Sum.inr (α:=Fin K)∘b) ρ (Sum.inr∘b) ρ (fixedColors h ν)):
    b∘ν=b ∧ reorderTrace ρ ν=ρ:=by
  obtain ⟨σ,A,B,C⟩:=labeled_graph_match (Sum.inr (α:=Fin K)∘b) (Sum.inr∘b) ρ ρ
    (fixedColors h ν) (fixedColors h 1) (fixed_injective h 1) (congrFun H)
  have E:ν=σ:=by
    apply Equiv.ext
    intro i
    apply Fin.castLE_injective h
    exact congrFun B i
  subst σ
  exact ⟨funext (fun i=>Sum.inr.inj ((congrFun A i).symm)),C.symm⟩

lemma even_match_word {K L N m:ℕ}(h:m≤N)(b:Fin m→Fin L)(ρ ν:Equiv.Perm (Fin m))
    (E:AllEvenAut b ρ)
    (H:matchingInventory h (Sum.inr (α:=Fin K)∘b) ρ (Sum.inr∘b) ρ (fixedColors h ν)):
    wordState (List.ofFn (colorWord (Sum.inr (α:=Fin K)∘b) ρ (fixedColors h ν)))=
      wordState (List.ofFn (colorWord (Sum.inr (α:=Fin K)∘b) ρ (fixedColors h 1))) :=by
  obtain ⟨A,B⟩:=matching_odd_automorphism h b ρ ν H
  have S:=E ν A B
  have T:=graph_relabel (Sum.inr (α:=Fin K)∘b) ρ ν (fixedColors h 1)
  change colorWord (Sum.inr (α:=Fin K)∘(b∘ν)) (reorderTrace ρ ν) (fixedColors h ν)=
      oddMode (K:=K)∘oddGraph b ρ (fixedColors h 1)∘ν at T
  rw [A,B] at T
  rw [T,actual_odd_permutation,S,one_smul]
  rfl

theorem odd_stable_nonzero {K L N m:ℕ}(h:m+2≤N)(b:Fin (m+2)→Fin L)(ρ:Equiv.Perm (Fin (m+2)))
    (D:∀i,ρ i≠i)(E:AllEvenAut b ρ):
    suPermTrace (N:=N) (Sum.inr (α:=Fin K)∘b) ρ≠0:=by
  let a:Fin (m+2)→Label K L:=Sum.inr∘b
  let u:=wordState (List.ofFn (colorWord (N:=N) a ρ (fixedColors h 1)))
  have U:u≠0:=by
    change wordState (List.ofFn (oddMode (K:=K)∘oddGraph b ρ (fixedColors h 1)))≠0
    apply odd_tuple_nonzero
    intro i j T
    exact fixed_injective h 1 (congrArg (fun p:Odd L N=>p.2.1) T)
  have CP:0<(matchSet h a ρ a ρ).card:=Finset.card_pos.mpr ⟨1,by unfold matchSet;rw [mem_filter];exact ⟨mem_univ _,rfl⟩⟩
  have CN:((matchSet h a ρ a ρ).card:ℂ)≠0:=by exact_mod_cast CP.ne'
  have S:(∑ν∈matchSet h a ρ a ρ,wordState (List.ofFn (colorWord a ρ (fixedColors h ν))))=
      ((matchSet h a ρ a ρ).card:ℂ) • u:=by
    calc
      _=∑ν∈matchSet h a ρ a ρ,u:=by
        apply sum_congr rfl
        intro ν V
        have H:matchingInventory h a ρ a ρ (fixedColors h ν):=(mem_filter.mp V).2
        exact even_match_word h b ρ ν E H
      _=_:=by simp [Nat.cast_smul_eq_nsmul]
  have R:=read_fixed_inventory h a ρ a ρ D
  intro Z
  change suPermTrace (N:=N) a ρ=0 at Z
  rw [Z,map_zero,map_zero,S] at R
  exact (smul_ne_zero CN U) R.symm

theorem odd_stable_criterion {K L N m:ℕ}(h:m+2≤N)(b:Fin (m+2)→Fin L)(ρ:Equiv.Perm (Fin (m+2))):
    suPermTrace (N:=N) (Sum.inr (α:=Fin K)∘b) ρ≠0↔
      (∀i,ρ i≠i)∧AllEvenAut b ρ:=by
  constructor
  · intro H
    constructor
    · intro i F
      exact H (fixed_cycle_zero (by omega) _ _ i F)
    · intro τ A B
      rcases Int.units_eq_one_or (sign τ) with E|E
      · exact E
      · exact False.elim (H (odd_automorphism_zero (by omega) b ρ τ A B E))
  · rintro ⟨D,E⟩
    exact odd_stable_nonzero h b ρ D E

#print axioms matching_odd_automorphism
#print axioms odd_stable_criterion
end AdS5CFT4.SUSY.FullMixed
