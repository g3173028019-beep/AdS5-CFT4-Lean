import AdS5CFT4.Localization.ChiralYoungHook
/-! # Exhaustive canonical Young-diagram readout at positive charge
An arbitrary antitone Young partition with positive top row is
a hook exactly when all lower rows have length at most one.
Construct its last positive row from the finite actual index set.
-/
noncomputable section
open Finset Real
namespace AdS5CFT4.Localization.ChiralArbitrary
open ChiralFermiNorm
theorem young_hook_shape(n:ℕ)(Y:Fin (n+2)→ℕ)(A:Antitone Y)
    (T:0 < Y 0)(B:Y 1≤1):∃ j:Fin (n+2),Y=hookDiagram j (Y 0):=by
  classical
  let s:=univ.filter (fun i:Fin (n+2)↦0 < Y i)
  have H:s.Nonempty:=⟨0,by simp [s,T]⟩
  let m:=s.max' H
  have M:0 < Y m:=(mem_filter.mp (max'_mem s H)).2
  let j:=m.rev
  have E:j.rev=m:=Fin.rev_rev m
  refine ⟨j,?_⟩
  funext i
  unfold hookDiagram
  by_cases I:i=0
  · subst i;simp
  · rw [if_neg I,E]
    have L:1 ≤ i :=by
      have h:i.val≠0:=fun e↦I (Fin.ext e)
      change 1 ≤ i.val
      omega
    have R:Y i≤1:=(A L).trans B
    by_cases K:i≤m
    · have P:=A K
      rw [if_pos K]
      omega
    · rw [if_neg K]
      by_contra Q
      have Z:0 < Y i:=Nat.pos_of_ne_zero Q
      have I':i∈s:=by simp [s,Z]
      exact K (le_max' s i I')

theorem every_positive_young(n:ℕ)(Y:Fin (n+2)→ℕ)(A:Antitone Y)
    (T:0 < Y 0)(t:ℝ):
    (2≤Y 1 ∧ unitMixed (occupancy Y) t=0) ∨
    (∃j:Fin (n+2),Y=hookDiagram j (Y 0) ∧
      unitMixed (occupancy Y) t=
        (-1:ℝ)^j.rev.val*exp (t^2/2)*t^(hookCharge j (Y 0))*
          ChiralExcitedGram.assoc j (hookCharge j (Y 0)) (t^2)/
          ((n+2:ℝ)*sqrt (rising j (hookCharge j (Y 0))))) :=by
  by_cases H:2≤Y 1
  · exact Or.inl ⟨H,young_nonhook_zero n Y A H t⟩
  · obtain ⟨j,E⟩:=young_hook_shape n Y A T (by omega)
    right
    refine ⟨j,E,?_⟩
    have C:=exact_young_hook j T t
    change unitMixed (occupancy (hookDiagram j (Y 0))) t=_ at C
    rw [←E] at C
    simpa [Nat.cast_add,show (n:ℝ)+1+1=n+2 by ring] using C
#print axioms young_hook_shape
#print axioms every_positive_young
end AdS5CFT4.Localization.ChiralArbitrary
