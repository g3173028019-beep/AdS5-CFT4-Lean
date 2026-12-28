import AdS5CFT4.SUSY.CoulombSupervertexKinematics
/-! Exact balanced flavour read of the physical δ⁸(Q) polynomial.
Each of the four R labels contributes its own actual two-leg
minor, not necessarily the same pair of legs. The Coulomb local
F⁴ supervertex's rational factor is cancelled in every such
component, using independent momentum conservation. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.Coulomb
open Matrix BigOperators
def flavorSelect(p:Fin 4→Fin 6):LegVector 4→ₗ[ℂ] (Fin 8→ℂ) where
 toFun w:=fun j=>w (pickLeg (pair6 (p (order.symm j).1)).1
   (pair6 (p (order.symm j).1)).2 (order.symm j).2,(order.symm j).1)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def flavorComponent(p:Fin 4→Fin 6):(⋀[ℂ]^8 (LegVector 4))→ₗ[ℂ] ℂ:=
 exteriorPower.alternatingMapLinearEquiv
  ((Pi.basisFun ℂ (Fin 8)).det.compLinearMap (flavorSelect p))
private def flavorReorder:Fin 8≃Fin 2×Fin 4:=order.symm.trans (Equiv.prodComm _ _)
lemma flavor_read_matrix(u:Spinors)(p:Fin 4→Fin 6):
 (Pi.basisFun ℂ (Fin 8)).toMatrix (fun i=>flavorSelect p (qFactors u i))=
 (Matrix.blockDiagonal (fun a:Fin 4=>spinBlock u (pair6 (p a)).1 (pair6 (p a)).2)).submatrix flavorReorder flavorReorder:=by
 ext i j
 change (if (order.symm i).1=(order.symm j).1 then
    u (pickLeg (pair6 (p (order.symm i).1)).1 (pair6 (p (order.symm i).1)).2 (order.symm i).2)
    (order.symm j).2 else 0)=_
 rfl
theorem actual_balanced_numerator(u:Spinors)(p:Fin 4→Fin 6):
 flavorComponent p (delta8Grade u)=∏a:Fin 4,angle u (p a):=by
 unfold flavorComponent delta8Grade
 rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,AlternatingMap.compLinearMap_apply,
    Module.Basis.det_apply,flavor_read_matrix,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal]
 simp [spinBlock_det,angle]

def F4Dressing(u v:Spinors):ℂ:=(bracket v 2 3)^2/(bracket u 0 1)^2
def F4Grade(u v:Spinors):⋀[ℂ]^8 (LegVector 4):=F4Dressing u v • delta8Grade u
def F4Supervertex(u v:Spinors):SuperPoly 4:=F4Dressing u v • delta8 u

theorem F4_Ward(u v:Spinors)(h:∀α d,totalP u v α d=0)(α d:Fin 2)(a b:Fin 4):
 totalQ u α a (F4Supervertex u v)=0 ∧ totalQbar v d b (F4Supervertex u v)=0:=
 dressed_ward u v h _ α d a b

theorem F4_component_local(u v:Spinors)(p:Fin 4→Fin 6)
 (h:∀α d,totalP u v α d=0)(ha:bracket u 0 1≠0):
 flavorComponent p (F4Grade u v)=
   angle u (p 0)*angle u (p 1)*dualSquare v (p 2)*dualSquare v (p 3):=by
 unfold F4Grade F4Dressing
 rw [map_smul,actual_balanced_numerator,smul_eq_mul]
 have H2:=actual_complementary_minor u v h ha (p 2)
 have H3:=actual_complementary_minor u v h ha (p 3)
 have Z2:dualSquare v (p 2)=bracket v 2 3*angle u (p 2)/bracket u 0 1:=by
  apply (eq_div_iff ha).2;rw [mul_comm,H2]
 have Z3:dualSquare v (p 3)=bracket v 2 3*angle u (p 3)/bracket u 0 1:=by
  apply (eq_div_iff ha).2;rw [mul_comm,H3]
 rw [Z2,Z3,Fin.prod_univ_four]
 field_simp <;> ring
theorem F4_gluon_01(u v:Spinors)(ha:bracket u 0 1≠0):
 gluonComponent 0 1 (F4Grade u v)=(bracket u 0 1)^2*(bracket v 2 3)^2:=by
 unfold F4Grade F4Dressing
 rw [dressed_gluon_component]
 field_simp <;> ring
#print axioms actual_balanced_numerator
#print axioms F4_Ward
#print axioms F4_component_local
#print axioms F4_gluon_01
end AdS5CFT4.SUSY.Ward.Coulomb
