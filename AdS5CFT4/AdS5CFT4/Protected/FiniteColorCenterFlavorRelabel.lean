import AdS5CFT4.Protected.FiniteColorCenterTraceLow
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.SUSY.FullMixed (colorReindex)
open scoped Classical BigOperators
variable {F:Type*}[Fintype F]{N n:ℕ}
theorem actual_literal_trace_relabel(N:ℕ)(f:Fin n→F)(s τ:P n):
 traceLiteral (N:=N) (f∘τ) ((τ.trans s).trans τ.symm)=traceLiteral (N:=N) f s:=by
 unfold traceLiteral wordLiteral
 conv_lhs=>rw [←Equiv.sum_comp (colorReindex (N:=N) τ)]
 apply sum_congr rfl;intro u _
 conv_rhs=>rw [←Equiv.prod_comp τ]
 apply prod_congr rfl;intro i _
 simp [entry,colorReindex,Function.comp_def]
lemma actual_literal_relabel_mem(N:ℕ)(f g:Fin n→F)(s τ:P n)(H:f∘τ=g):traceLiteral (N:=N) g s∈literalTraceSpan N f:=by
 have R:=actual_literal_trace_relabel N f (τ*s*τ⁻¹) τ
 have Z:((τ.trans (τ*s*τ⁻¹)).trans τ.symm)=s:=by ext i;simp [Equiv.Perm.mul_apply]
 rw [H,Z] at R
 rw [R];exact actual_literal_trace_mem N f _
def deleteSwap(a b:Fin (n+1)):{i:Fin (n+1)//i≠a}≃{i:Fin (n+1)//i≠b} where
 toFun i:=⟨Equiv.swap a b i.val,fun E=>i.property ((Equiv.swap a b).injective (E.trans (Equiv.swap_apply_left a b).symm))⟩
 invFun i:=⟨Equiv.swap a b i.val,fun E=>i.property ((Equiv.swap a b).injective (E.trans (Equiv.swap_apply_right a b).symm))⟩
 left_inv:=by intro i;apply Subtype.ext;simp
 right_inv:=by intro i;apply Subtype.ext;simp
def deleteRelabel(i:Fin (n+1)):P n:=(deleteSlotEq i).trans ((deleteSwap i 0).trans (deleteSlotEq 0).symm)
lemma actual_delete_relabel(g:F)(f:Fin n→F)(i:Fin (n+1))(H:(Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) i=g):f∘deleteRelabel i=(Fin.cons (α:=fun _ : Fin (n+1)=>F) g f)∘i.succAbove:=by
 let A:=Fin.cons (α:=fun _ : Fin (n+1)=>F) g f
 have H0:A i=A 0:=by simpa only [A,Fin.cons_zero] using H
 have M:A∘Equiv.swap i 0=A:=by
   funext j;change A (Equiv.swap i 0 j)=A j
   by_cases J:j=i
   · subst j;rw [Equiv.swap_apply_left];exact H0.symm
   · by_cases L:j=0
     · subst j;rw [Equiv.swap_apply_right];exact H0
     · rw [Equiv.swap_apply_of_ne_of_ne J L]
 funext j
 have R:deleteSlotEq 0 (deleteRelabel i j)=deleteSwap i 0 (deleteSlotEq i j):=by simp [deleteRelabel]
 have Z:(0:Fin (n+1)).succAbove (deleteRelabel i j)=Equiv.swap i 0 (i.succAbove j):=congrArg Subtype.val R
 change f (deleteRelabel i j)=A (i.succAbove j)
 calc _=A ((0:Fin (n+1)).succAbove (deleteRelabel i j)):=by simp [A,Fin.succAbove_zero]
      _=A (Equiv.swap i 0 (i.succAbove j)):=congrArg A Z
      _=_:=congrFun M _
lemma actual_deleted_flavor_mem(N:ℕ)(g:F)(f:Fin n→F)(i:Fin (n+1))(H:(Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) i=g)(s:P (n+1)):
 deletedTrace N (Fin.cons (α:=fun _ : Fin (n+1)=>F) g f) i s∈literalTraceSpan N f:=
 actual_literal_relabel_mem N f ((Fin.cons (α:=fun _ : Fin (n+1)=>F) g f)∘i.succAbove) (deleteSlotPerm i s) (deleteRelabel i) (actual_delete_relabel g f i H)
#print axioms actual_literal_trace_relabel
#print axioms actual_delete_relabel
#print axioms actual_deleted_flavor_mem
end AdS5CFT4.Protected.MultiFlavorJM
