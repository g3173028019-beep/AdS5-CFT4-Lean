import AdS5CFT4.Protected.FiniteColorSUPlanarResidual
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open scoped Classical BigOperators
variable {F:Type*}[Fintype F]{N n:ℕ}
def deleteSlotEq(a:Fin (n+1)):Fin n≃{i:Fin (n+1)//i≠a}:=
 Equiv.ofBijective (fun i=>⟨a.succAbove i,Fin.succAbove_ne a i⟩) (by
   constructor
   · intro i j h;exact Fin.succAbove_right_injective (congrArg Subtype.val h)
   · rintro ⟨i,h⟩;obtain ⟨j,J⟩:=Fin.exists_succAbove_eq h;exact ⟨j,Subtype.ext J⟩)
lemma delete_slot_read(a:Fin (n+1))(i:Fin n):(deleteSlotEq a i).val=a.succAbove i:=rfl
def fixedSlotPerm(a:Fin (n+1))(s:P (n+1))(H:s a=a):Equiv.Perm {i:Fin (n+1)//i≠a} where
 toFun i:=⟨s i.val,fun E=>i.property (s.injective (E.trans H.symm))⟩
 invFun i:=⟨s.symm i.val,by intro E;apply i.property;have J:=s.apply_symm_apply i.val;rw [E,H] at J;exact J.symm⟩
 left_inv:=by intro i;apply Subtype.ext;simp
 right_inv:=by intro i;apply Subtype.ext;simp
def deleteFixedPerm(a:Fin (n+1))(s:P (n+1))(H:s a=a):P n:=(deleteSlotEq a).trans ((fixedSlotPerm a s H).trans (deleteSlotEq a).symm)
lemma delete_fixed_perm_read(a:Fin (n+1))(s:P (n+1))(H:s a=a)(i:Fin n):
 a.succAbove (deleteFixedPerm a s H i)=s (a.succAbove i):=by
 have E:deleteSlotEq a (deleteFixedPerm a s H i)=fixedSlotPerm a s H (deleteSlotEq a i):=by simp [deleteFixedPerm]
 exact congrArg Subtype.val E
lemma actual_deleted_word(f:Fin (n+1)→F)(a:Fin (n+1))(s:P (n+1))(H:s a=a)(r:Fin N)(v:{i:Fin (n+1)//i≠a}→Fin N):
 wordLiteral f s (centerCutColors a (r,v)) (univ.erase a)=wordLiteral (f∘a.succAbove) (deleteFixedPerm a s H) (v∘deleteSlotEq a) univ:=by
 let emb:Fin n↪Fin (n+1):=⟨a.succAbove,Fin.succAbove_right_injective⟩
 have S:(univ:Finset (Fin n)).map emb=univ.erase a:=by ext i;simp [emb,Fin.exists_succAbove_eq_iff]
 unfold wordLiteral
 rw [←S,prod_map]
 apply prod_congr rfl;intro i _
 have A:a.succAbove i≠a:=Fin.succAbove_ne a i
 have B:s (a.succAbove i)≠a:=fun E=>A (s.injective (E.trans H.symm))
 have Z:deleteSlotEq a (deleteFixedPerm a s H i)=⟨s (a.succAbove i),B⟩:=Subtype.ext (delete_fixed_perm_read a s H i)
 change X (entry f s (centerCutColors a (r,v)) (a.succAbove i))=X (entry (f∘a.succAbove) (deleteFixedPerm a s H) (v∘deleteSlotEq a) i)
 simp [entry,centerCutColors,A,B,Z,delete_slot_read,Function.comp_apply]
 exact congrArg v (Subtype.ext (delete_slot_read a i).symm)
theorem actual_fixed_slot_factor(f:Fin (n+1)→F)(a:Fin (n+1))(s:P (n+1))(H:s a=a):
 traceLiteral (N:=N) f s=traceLiteral (N:=N) (f∘a.succAbove) (deleteFixedPerm a s H)*centerDiagonal N (f a):=by
 unfold traceLiteral centerDiagonal
 rw [←Equiv.sum_comp (centerCutColors a),Fintype.sum_prod_type,sum_comm]
 simp_rw [center_fixed_word f a s H,actual_deleted_word f a s H,←mul_sum]
 rw [←sum_mul]
 congr 1
 exact Equiv.sum_comp (Equiv.arrowCongr (deleteSlotEq a).symm (Equiv.refl (Fin N))) (fun u:Coloring N n=>wordLiteral (f∘a.succAbove) (deleteFixedPerm a s H) u univ)
#print axioms delete_fixed_perm_read
#print axioms actual_deleted_word
#print axioms actual_fixed_slot_factor
end AdS5CFT4.Protected.MultiFlavorJM
