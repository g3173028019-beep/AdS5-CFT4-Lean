import AdS5CFT4.Localization.BubbleRankTwoCharacter
/-! # Actual weight multiplicities of two fundamental charge labels
For distinct colours the ordered assignments of a fixed screened
integer charge consist of exactly the two permutations. For the
unscreened doubled colour the assignment is unique. Hence the resolved
fixed-point multiplicity of two agrees with the ordered tensor square,
not the isolated symmetric character of multiplicity one. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.BubbleRankTwo

theorem charge_comm{N:ℕ}(i j:Fin N):charge i j=charge j i:=by
  funext k
  unfold charge
  ring

theorem pair_fiber{N:ℕ}(i j a b:Fin N)(A:a≠b):
    charge i j=charge a b↔(i=a ∧ j=b)∨(i=b ∧ j=a):=by
  constructor
  · intro E
    have H:=congrFun E a
    have J:=congrFun E b
    simp only [charge,A,A.symm,if_true,if_false,add_zero,zero_add] at H J
    by_cases I:i=a
    · subst i
      have K:j=b:=by
        by_contra K
        simp [A.symm,K,Ne.symm K] at J
      exact Or.inl ⟨rfl,K⟩
    · have K:j=a:=by
        by_contra K
        simp [I,Ne.symm I,K,Ne.symm K] at H
      subst j
      have L:i=b:=by
        by_contra L
        simp [L,Ne.symm L,A.symm] at J
      exact Or.inr ⟨L,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact charge_comm _ _

theorem double_fiber{N:ℕ}(i j a:Fin N):charge i j=charge a a↔i=a ∧ j=a:=by
  constructor
  · intro E
    have H:=congrFun E a
    simp only [charge,if_true] at H
    constructor
    · by_contra I
      have J:a≠i:=Ne.symm I
      rw [if_neg J] at H
      split at H <;>norm_num at H
    · by_contra I
      have J:a≠j:=Ne.symm I
      rw [if_neg J] at H
      split at H <;>norm_num at H
  · rintro ⟨rfl,rfl⟩
    rfl

theorem screened_order_count{N:ℕ}(a b:Fin N)(D:a≠b):
    ((univ:Finset (Fin N×Fin N)).filter (fun z↦charge z.1 z.2=charge a b)).card=2:=by
  have E:(univ:Finset (Fin N×Fin N)).filter (fun z↦charge z.1 z.2=charge a b)={(a,b),(b,a)}:=by
    ext z
    rw [mem_filter,pair_fiber _ _ _ _ D]
    simp [Prod.ext_iff]
  rw [E,card_insert_of_notMem (by simp [D,Prod.ext_iff]),card_singleton]

theorem unscreened_order_count{N:ℕ}(a:Fin N):
    ((univ:Finset (Fin N×Fin N)).filter (fun z↦charge z.1 z.2=charge a a)).card=1:=by
  have E:(univ:Finset (Fin N×Fin N)).filter (fun z↦charge z.1 z.2=charge a a)={(a,a)}:=by
    ext z
    rw [mem_filter,double_fiber]
    simp [Prod.ext_iff]
  rw [E,card_singleton]

#print axioms screened_order_count
#print axioms unscreened_order_count
end AdS5CFT4.Localization.BubbleRankTwo
