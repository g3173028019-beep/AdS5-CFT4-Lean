import AdS5CFT4.Localization.SurfaceCPOGaussian
import Mathlib.Data.Fintype.Perm
/-! A real orientation-reversing Wick involution on any finite list
of off-diagonal directed color pairs is EXACTLY one bijection between
the two opposite directed fibers for every upper edge. This is the
repeated-color combinatorics of the actual complex Gaussian, not an
assumed distinct-color pairing model. -/
noncomputable section
open Finset
open scoped Classical
namespace AdS5CFT4.Localization.SurfacePairing
variable {I : Type*} [Fintype I] [LinearOrder I] {q:ℕ}
abbrev Edge := I×I
abbrev Upper(I:Type*)[LT I]:= {e:I×I//e.1<e.2}
abbrev Fiber(w:Fin q→I×I)(e:I×I):= {i:Fin q//w i=e}
abbrev Match(w:Fin q→I×I):= {p:Equiv.Perm (Fin q)//(∀i,p (p i)=i)∧(∀i,w (p i)=(w i).swap)}
abbrev Choices(w:Fin q→I×I):=∀e:Upper I,Fiber w e.val≃Fiber w e.val.swap

def fiberEquiv(w:Fin q→I×I)(p:Match w)(e:Upper I):Fiber w e.val≃Fiber w e.val.swap where
  toFun i:=⟨p.val i,by rw [p.property.2,i.property]⟩
  invFun j:=⟨p.val j,by rw [p.property.2,j.property,Prod.swap_swap]⟩
  left_inv i:=Subtype.ext (p.property.1 i)
  right_inv j:=Subtype.ext (p.property.1 j)

lemma lower_upper(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2)(i:Fin q)(H:¬(w i).1<(w i).2):
    (w i).2<(w i).1:=lt_of_le_of_ne (le_of_not_gt H) (Ne.symm (W i))
def fromChoices(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2)(g:Choices w)(i:Fin q):Fin q:=
  if h:(w i).1<(w i).2 then (g ⟨w i,h⟩ ⟨i,rfl⟩).val
  else ((g ⟨(w i).swap,lower_upper w W i h⟩).symm ⟨i,(Prod.swap_swap (w i)).symm⟩).val

lemma choice_swap(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2)(g:Choices w)(i:Fin q):
    w (fromChoices w W g i)=(w i).swap:=by
  unfold fromChoices
  split_ifs with H
  · exact (g ⟨w i,H⟩ ⟨i,rfl⟩).property
  · exact ((g ⟨(w i).swap,lower_upper w W i H⟩).symm _).property

lemma choice_upper(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2)(g:Choices w)(e:Upper I)
    (i:Fiber w e.val):fromChoices w W g i=(g e i).val:=by
  rcases e with ⟨e,E⟩
  rcases i with ⟨i,H⟩
  change w i=e at H
  subst e
  unfold fromChoices
  rw [dif_pos E]

lemma choice_lower(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2)(g:Choices w)(e:Upper I)
    (i:Fiber w e.val.swap):fromChoices w W g i=((g e).symm i).val:=by
  rcases e with ⟨e,E⟩
  rcases i with ⟨i,H⟩
  change w i=e.swap at H
  have A:(w i).swap=e:=by rw [H,Prod.swap_swap]
  subst e
  unfold fromChoices
  change (w i).2<(w i).1 at E
  simp only [Subtype.coe_mk]
  rw [dif_neg E.not_gt]

lemma choice_involutive(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2)(g:Choices w):
    Function.Involutive (fromChoices w W g):=by
  intro i
  by_cases H:(w i).1<(w i).2
  · let e:Upper I:=⟨w i,H⟩
    let j:Fiber w e.val:=⟨i,rfl⟩
    change fromChoices w W g (fromChoices w W g j) = j.val
    rw [choice_upper,choice_lower,Equiv.symm_apply_apply]
  · let e:Upper I:=⟨(w i).swap,lower_upper w W i H⟩
    let j:Fiber w e.val.swap:=⟨i,(Prod.swap_swap _).symm⟩
    change fromChoices w W g (fromChoices w W g j)=j.val
    rw [choice_lower,choice_upper,Equiv.apply_symm_apply]

def matchingEquiv(w:Fin q→I×I)(W:∀i,(w i).1≠(w i).2):Match w≃Choices w where
  toFun p:=fiberEquiv w p
  invFun g:=⟨{ toFun:=fromChoices w W g, invFun:=fromChoices w W g,
                left_inv:=choice_involutive w W g,right_inv:=choice_involutive w W g},
    ⟨choice_involutive w W g,choice_swap w W g⟩⟩
  left_inv p:=by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases H:(w i).1<(w i).2
    · exact choice_upper w W _ ⟨w i,H⟩ ⟨i,rfl⟩
    · exact choice_lower w W _ ⟨(w i).swap,lower_upper w W i H⟩ ⟨i,(Prod.swap_swap _).symm⟩
  right_inv g:=by
    funext e
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact choice_upper w W g e i

#print axioms matchingEquiv
end AdS5CFT4.Localization.SurfacePairing
