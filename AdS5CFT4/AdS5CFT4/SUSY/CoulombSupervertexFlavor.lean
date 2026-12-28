import AdS5CFT4.SUSY.CoulombSupervertexComponent
/-! No unbalanced-flavour exterior coefficient is hidden by
the flavour-balanced read: each actual determinant term
would require a bijection matching every row's R label to the
two columns of that flavour. Thus those components vanish,
independently of the regular momentum chart. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.Coulomb
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
def arbitrarySelect(q:Fin 8→Fin 4×Fin 4):LegVector 4→ₗ[ℂ] (Fin 8→ℂ) where
 toFun w:=fun j=>w (q j)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def arbitraryComponent(q:Fin 8→Fin 4×Fin 4):(⋀[ℂ]^8 (LegVector 4))→ₗ[ℂ] ℂ:=
 exteriorPower.alternatingMapLinearEquiv
  ((Pi.basisFun ℂ (Fin 8)).det.compLinearMap (arbitrarySelect q))
def flavorColumnEquiv(a:Fin 4):Fin 2≃{j:Fin 8 // (order.symm j).1=a} where
 toFun d:=⟨order (a,d),by simp⟩
 invFun j:=(order.symm j.val).2
 left_inv d:=by simp
 right_inv j:=by
  apply Subtype.ext
  have E:(a,(order.symm j.val).2)=order.symm j.val:=by exact Prod.ext j.property.symm rfl
  change order (a,(order.symm j.val).2)=j.val
  rw [E,Equiv.apply_symm_apply]

lemma flavor_column_count(a:Fin 4):Fintype.card {j:Fin 8 // (order.symm j).1=a}=2:=by
 have H:=Fintype.card_congr (flavorColumnEquiv a)
 simpa using H.symm

lemma arbitrary_read_matrix(u:Spinors)(q:Fin 8→Fin 4×Fin 4):
 (Pi.basisFun ℂ (Fin 8)).toMatrix (fun i=>arbitrarySelect q (qFactors u i))=
   (fun r j=>if (q r).2=(order.symm j).1 then u (q r).1 (order.symm j).2 else 0):=rfl

theorem actual_unbalanced_vanish(u:Spinors)(q:Fin 8→Fin 4×Fin 4)(a:Fin 4)
 (bad:Fintype.card {j:Fin 8 // (q j).2=a}≠2):arbitraryComponent q (delta8Grade u)=0:=by
 unfold arbitraryComponent delta8Grade
 rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,AlternatingMap.compLinearMap_apply,
    Module.Basis.det_apply,arbitrary_read_matrix]
 change (Matrix.of (fun r j:Fin 8=>if (q r).2=(order.symm j).1 then u (q r).1 (order.symm j).2 else 0)).det=0
 rw [Matrix.det_apply]
 apply Finset.sum_eq_zero
 intro σ _
 have existsMismatch:∃i:Fin 8,(q (σ i)).2≠(order.symm i).1:=by
  by_contra! e
  let E:{j:Fin 8 // (order.symm j).1=a}≃{j:Fin 8 // (q j).2=a}:=
     Equiv.subtypeEquiv σ (fun j=>by rw [e j])
  have H:=Fintype.card_congr E
  rw [flavor_column_count] at H
  exact bad H.symm
 obtain ⟨i,hi⟩:=existsMismatch
 have Z:(∏j:Fin 8,(if (q (σ j)).2=(order.symm j).1 then u (q (σ j)).1 (order.symm j).2 else 0))=0:=
  Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
 change Equiv.Perm.sign σ • (∏j:Fin 8,(if (q (σ j)).2=(order.symm j).1 then u (q (σ j)).1 (order.symm j).2 else 0))=0
 rw [Z,smul_zero]
theorem F4_unbalanced_vanish(u v:Spinors)(q:Fin 8→Fin 4×Fin 4)(a:Fin 4)
 (bad:Fintype.card {j:Fin 8 // (q j).2=a}≠2):arbitraryComponent q (F4Grade u v)=0:=by
 unfold F4Grade
 rw [map_smul,actual_unbalanced_vanish u q a bad,smul_zero]
#print axioms flavor_column_count
#print axioms actual_unbalanced_vanish
#print axioms F4_unbalanced_vanish
end AdS5CFT4.SUSY.Ward.Coulomb
