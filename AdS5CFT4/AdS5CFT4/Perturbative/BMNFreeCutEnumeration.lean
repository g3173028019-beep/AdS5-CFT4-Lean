import AdS5CFT4.Perturbative.BMNFreeCutFiber

/-! Group the exact leading free Wick coefficient by its
actual relative link permutation, rather than by Wick
bijection. For a daughter with a unique impurity anchor
and a vacuum cycle, every nonempty compatible cut fiber
has precisely the length of that vacuum cycle. Thus the
whole graph coefficient reduces to the number of distinct
compatible transposition cuts, with no missing color
multiplicity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Finset Equiv Equiv.Perm
open AdS5CFT4.Protected.ColorLoops
open scoped Classical

variable {n a b:ℕ}{κ:Type*}[Fintype κ]
def RelativeFiber(f g:Fin n→κ)(s t q:Equiv.Perm (Fin n)):Type:=
  {p:Equiv.Perm (Fin n)//f∘p=g ∧ loopPerm s t p=q}

noncomputable instance relativeFiberFintype(f g:Fin n→κ)(s t q:Equiv.Perm (Fin n)):
    Fintype (RelativeFiber f g s t q):=by unfold RelativeFiber;infer_instance

theorem actual_fiber_grouping(f g:Fin n→κ)(s t:Equiv.Perm (Fin n)):
    cutCount f g s t=∑q:Equiv.Perm (Fin n),if q.IsSwap then
      Fintype.card (RelativeFiber f g s t q) else 0:=by
  unfold cutCount
  have H(p:Equiv.Perm (Fin n)):
      (if f∘p=g ∧ (loopPerm s t p).IsSwap then (1:ℕ) else 0)=
      ∑q:Equiv.Perm (Fin n),if f∘p=g ∧ loopPerm s t p=q ∧ q.IsSwap then 1 else 0:=by
    rw [sum_eq_single (loopPerm s t p)]
    · simp
    · intro q _ E;simp [Ne.symm E]
    · simp
  simp_rw [H]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  by_cases Q:q.IsSwap
  · simp only [Q,and_true,if_true]
    simp [RelativeFiber,Fintype.card_subtype]
  · simp [Q]

theorem compatible_or_zero (j:Fin (a+1))(e:DaughterSites a b≃Fin n)
    (g:Fin n→Fin 3)(s q:Equiv.Perm (Fin n))(Q:q.IsSwap):
    Fintype.card (RelativeFiber (daughterFlavor j∘e.symm) g s (e.permCongr (daughterRotation a b)) q)=
      if Nonempty (RelativeFiber (daughterFlavor j∘e.symm) g s (e.permCongr (daughterRotation a b)) q)
      then b+1 else 0:=by
  by_cases H:Nonempty (RelativeFiber (daughterFlavor j∘e.symm) g s (e.permCongr (daughterRotation a b)) q)
  · rw [if_pos H]
    obtain ⟨u,v,_,rfl⟩:=Q
    let p₀:FixedCutFiber (daughterFlavor j∘e.symm) g s (e.permCongr (daughterRotation a b)) u v:=
      Classical.choice H
    exact actual_cut_fiber_multiplicity j e g s u v p₀
  · rw [if_neg H]
    exact Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp H)

def compatibleCuts(j:Fin (a+1))(e:DaughterSites a b≃Fin n)
    (g:Fin n→Fin 3)(s:Equiv.Perm (Fin n)):ℕ:=
  ∑q:Equiv.Perm (Fin n),if q.IsSwap ∧
    Nonempty (RelativeFiber (daughterFlavor j∘e.symm) g s (e.permCongr (daughterRotation a b)) q)
    then 1 else 0

theorem actual_cut_multiplicity (j:Fin (a+1))(e:DaughterSites a b≃Fin n)
    (g:Fin n→Fin 3)(s:Equiv.Perm (Fin n)):
    cutCount (daughterFlavor j∘e.symm) g s (e.permCongr (daughterRotation a b))=
      (b+1)*compatibleCuts j e g s:=by
  rw [actual_fiber_grouping]
  unfold compatibleCuts
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  by_cases Q:q.IsSwap
  · rw [if_pos Q,compatible_or_zero j e g s q Q]
    by_cases H:Nonempty (RelativeFiber (daughterFlavor j∘e.symm) g s (e.permCongr (daughterRotation a b)) q)
    · simp [Q,H]
    · simp [Q,H]
  · simp [Q]

#print axioms actual_fiber_grouping
#print axioms actual_cut_multiplicity
end AdS5CFT4.Perturbative.BMNFreeSplit
