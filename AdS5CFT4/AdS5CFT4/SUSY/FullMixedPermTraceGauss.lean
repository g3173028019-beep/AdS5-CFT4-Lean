import AdS5CFT4.SUSY.FullMixedWordGauss
/-! Actual arbitrary multitraces are gauge-singlet states, by
cancellation of left and predecessor-right insertions in the
literal finite-color sum. Fixed points of the trace permutation
(length-one cycles) and arbitrary color collisions are included. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def colorWord {K L N m : ℕ} (x : Fin m→Label K L) (π : Equiv.Perm (Fin m))
    (c : Fin m→Fin N) : Fin m→MMode K L N := fun i=>(x i,c i,c (π i))

def swapAt {N m : ℕ} (a b : Fin N) (t : Fin m) :
    (Fin m→Fin N) ≃ (Fin m→Fin N) where
  toFun c i:=if i=t then Equiv.swap a b (c i) else c i
  invFun c i:=if i=t then Equiv.swap a b (c i) else c i
  left_inv c:=by
    funext i
    by_cases H:i=t <;> simp [H]
  right_inv c:=by
    funext i
    by_cases H:i=t <;> simp [H]

@[simp] lemma swapAt_hit {N m : ℕ} (a b : Fin N) (t : Fin m) (c : Fin m→Fin N) :
    swapAt a b t c t=Equiv.swap a b (c t) := by simp [swapAt]

lemma swapAt_away {N m : ℕ} (a b : Fin N) (t i : Fin m) (c : Fin m→Fin N)
    (h : i≠t) : swapAt a b t c i=c i := by simp [swapAt,h]

lemma swapAt_colorWord {K L N m : ℕ} (a b : Fin N) (x : Fin m→Label K L)
    (π : Equiv.Perm (Fin m)) (c : Fin m→Fin N) (t : Fin m) (h : c t=b) :
    Function.update (colorWord x π c) t (x t,a,c (π t)) =
      Function.update (colorWord x π (swapAt a b t c)) (π.symm t)
        (x (π.symm t),swapAt a b t c (π.symm t),b) := by
  have H : swapAt a b t c t=a:=by rw [swapAt_hit,h,Equiv.swap_apply_right]
  funext i
  have he : π i=t ↔ i=π.symm t := by
    constructor
    · intro E;rw [←E,Equiv.symm_apply_apply]
    · intro E;rw [E,Equiv.apply_symm_apply]
  by_cases p:i=t <;> by_cases q:i=π.symm t
  · subst i
    have R:π t=t:=he.mpr q
    rw [←q,Function.update_self,Function.update_self]
    rw [R,h,H]
  · subst i
    have R:π t≠t:=fun E=>q (he.mp E)
    rw [Function.update_self,Function.update_of_ne q]
    change (x t,a,c (π t))=(x t,swapAt a b t c t,swapAt a b t c (π t))
    rw [H,swapAt_away _ _ _ _ _ R]
  · have R:π i=t:=he.mpr q
    rw [Function.update_of_ne p,←q,Function.update_self]
    change (x i,c i,c (π i))=(x i,swapAt a b t c i,b)
    rw [R,h,swapAt_away _ _ _ _ _ p]
  · have R:π i≠t:=fun E=>q (he.mp E)
    rw [Function.update_of_ne p,Function.update_of_ne q]
    change (x i,c i,c (π i))=(x i,swapAt a b t c i,swapAt a b t c (π i))
    rw [swapAt_away _ _ _ _ _ p,swapAt_away _ _ _ _ _ R]

theorem actual_slot_cancel {K L N m : ℕ} (a b : Fin N) (x : Fin m→Label K L)
    (π : Equiv.Perm (Fin m)) (c : Fin m→Fin N) (t : Fin m) :
    leftSlot a b (colorWord x π c) t =
      rightSlot a b (colorWord x π (swapAt a b t c)) (π.symm t) := by
  unfold leftSlot rightSlot colorWord
  simp only [Equiv.apply_symm_apply,swapAt_hit]
  by_cases H:c t=b
  · simp only [H,Equiv.swap_apply_right,if_true]
    exact congrArg (fun f=>wordState (List.ofFn f)) (swapAt_colorWord a b x π c t H)
  · have E : a≠Equiv.swap a b (c t) := by
      intro E
      apply H
      apply (Equiv.swap a b).injective
      rw [←E,Equiv.swap_apply_right]
    simp [H,Ne.symm H,E]

theorem actual_permTrace_singlet {K L N m : ℕ} (a b : Fin N)
    (x : Fin m→Label K L) (π : Equiv.Perm (Fin m)) :
    G a b (permTrace (N:=N) x π)=0 := by
  unfold permTrace
  rw [map_sum]
  simp_rw [actual_G_slots]
  change (∑ c : Fin m→Fin N,((∑t,leftSlot a b (colorWord x π c) t)-
    (∑t,rightSlot a b (colorWord x π c) t)))=0
  rw [sum_sub_distrib,sub_eq_zero]
  calc
    _=∑t,∑c : Fin m→Fin N,leftSlot a b (colorWord x π c) t := sum_comm
    _=∑t,∑c : Fin m→Fin N,rightSlot a b (colorWord x π (swapAt a b t c)) (π.symm t) := by
      simp_rw [actual_slot_cancel]
    _=∑t,∑c : Fin m→Fin N,rightSlot a b (colorWord x π c) (π.symm t) := by
      apply sum_congr rfl
      intro t _
      exact Equiv.sum_comp (swapAt a b t) (fun c : Fin m→Fin N=>rightSlot a b (colorWord x π c) (π.symm t))
    _=∑t,∑c : Fin m→Fin N,rightSlot a b (colorWord x π c) t :=
      Equiv.sum_comp π.symm (fun t=>∑c : Fin m→Fin N,rightSlot a b (colorWord x π c) t)
    _=_:=sum_comm

#print axioms actual_slot_cancel
#print axioms actual_permTrace_singlet
end AdS5CFT4.SUSY.FullMixed
