import AdS5CFT4.Perturbative.MHVSoftDenominator
import AdS5CFT4.SUSY.MHVComponent

/-! A genuine nonzero Grassmann-degree-one soft-state
component of the selected MHV superamplitude. One hard
leg r carries all four R flavors (negative gluon), the
second hard leg b carries three, and the soft leg one.
The actual exterior determinant gives λ-soft power
one, hence an ε⁻¹ soft-gluino pole, unlike the ε⁻²
positive gluon pole. No component coefficient is
inserted through a little-group ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MHVSoft
open Finset AdS5CFT4.SUSY AdS5CFT4.SUSY.Ward AdS5CFT4.Perturbative.Dual
open scoped Classical
variable {n:ℕ}

def flavorPick (r b s:Fin n)(A B:Fin 4)(i:Fin 2):Fin n:=
  if i=0 then r else if B=A then s else b

def selectMixed (r b s:Fin n)(A:Fin 4):Ward.LegVector n→ₗ[ℂ] (Fin 8→ℂ) where
  toFun w:=fun j=>w (flavorPick r b s A (Ward.order.symm j).1 (Ward.order.symm j).2,
    (Ward.order.symm j).1)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def mixedComponent(r b s:Fin n)(A:Fin 4):
    (⋀[ℂ]^8 (Ward.LegVector n))→ₗ[ℂ]ℂ:=
  exteriorPower.alternatingMapLinearEquiv
    ((Pi.basisFun ℂ (Fin 8)).det.compLinearMap (selectMixed r b s A))

def mixedBlock(u:Fin n→Weyl)(r b s:Fin n)(A B:Fin 4):Matrix (Fin 2) (Fin 2) ℂ:=
  fun i α=>u (flavorPick r b s A B i) α

theorem mixedBlock_det(u:Fin n→Weyl)(r b s:Fin n)(A B:Fin 4):
    (mixedBlock u r b s A B).det=if B=A then angle (u r) (u s) else angle (u r) (u b):=by
  by_cases H:B=A <;>simp [mixedBlock,Matrix.det_fin_two,flavorPick,angle,H]

private def mixReorder:Fin 8≃Fin 2×Fin 4:=Ward.order.symm.trans (Equiv.prodComm _ _)

theorem actual_mixed_matrix(u:Fin n→Weyl)(r b s:Fin n)(A:Fin 4):
    (Pi.basisFun ℂ (Fin 8)).toMatrix (fun i=>(selectMixed r b s A) (Ward.qFactors u i))=
      (Matrix.blockDiagonal (fun B:Fin 4=>mixedBlock u r b s A B)).submatrix mixReorder mixReorder:=by
  ext i j
  rfl

theorem actual_mixed_numerator(u:Fin n→Weyl)(r b s:Fin n)(A:Fin 4):
    mixedComponent r b s A (Ward.delta8Grade u)=angle (u r) (u s)*(angle (u r) (u b))^3:=by
  unfold mixedComponent Ward.delta8Grade
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,AlternatingMap.compLinearMap_apply,
    Module.Basis.det_apply,actual_mixed_matrix,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal]
  simp_rw [mixedBlock_det]
  rw [←mul_prod_erase _ _ (mem_univ A)]
  simp only [if_true]
  congr 1
  have E:(∏B∈(univ:Finset (Fin 4)).erase A,if B=A then angle (u r) (u s) else angle (u r) (u b))=
      ∏_B∈(univ:Finset (Fin 4)).erase A,angle (u r) (u b):=by
    apply prod_congr rfl;intro B H;simp [(mem_erase.mp H).1]
  rw [E,prod_const,card_erase_of_mem (mem_univ A),card_univ,Fintype.card_fin]

def mixedAmplitude(u:Fin n→Weyl)(r b s:Fin n)(A:Fin 4):ℂ:=
  (cyclicDenom u)⁻¹*mixedComponent r b s A (Ward.delta8Grade u)

theorem soft_gluino_exact {m:ℕ}(u:Fin (m+1)→Weyl)(s:Weyl)(ε:ℂ)
    (r b:Fin (m+1))(A:Fin 4)
    (HA:angle (u (Fin.last m)) s≠0)(HB:angle s (u 0)≠0)
    (HD:openChain u≠0)(E:ε≠0):
    ε*mixedAmplitude (softU u s ε) r.castSucc b.castSucc (Fin.last (m+1)) A=
      (angle (u r) s*(angle (u r) (u b))^3)/
        (openChain u*angle (u (Fin.last m)) s*angle s (u 0)):=by
  rw [mixedAmplitude,actual_mixed_numerator,softU_hard,softU_hard,softU_last,
    angle_softL,actual_soft_cyclic]
  field_simp [HA,HB,HD,E]
  <;>ring

#print axioms actual_mixed_numerator
#print axioms soft_gluino_exact
end AdS5CFT4.Perturbative.MHVSoft
