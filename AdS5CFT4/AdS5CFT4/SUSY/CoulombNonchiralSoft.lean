import AdS5CFT4.SUSY.CoulombNonchiralVertex
import AdS5CFT4.SUSY.MHVComponent

/-! # Literal six-point maximal-weight soft component

Hard legs 0,1 have the two left ψ creations and hard legs 2,3
the two right creations. Legs 4,5 remain their bottom scalar
vacuum. The determinant extraction is of the original mixed
degree-eight element. Its four actual 2×2 minors give the local
four-derivative coefficient, independent of the two soft
momenta. No chiral rational pole assumption is used.
-/
noncomputable section
namespace AdS5CFT4.SUSY.CoulombNonchiral
open Ward Matrix BigOperators

abbrev SixSpin := Fin 6→Weyl

def graded (u v:SixSpin):⋀[ℂ]^8 (LegVector 6):=
  exteriorPower.ιMulti ℂ 8 (factors u v)
lemma graded_read (u v:SixSpin):(graded u v:SuperPoly 6)=vertex u v:=rfl

def hardPair (a:Fin 4)(s:Fin 2):Fin 6:=
  if a.val<2 then pickLeg 0 1 s else pickLeg 2 3 s

def hardSelect:LegVector 6→ₗ[ℂ] (Fin 8→ℂ) where
  toFun w:=fun j=>w (hardPair (order.symm j).1 (order.symm j).2,(order.symm j).1)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def hardComponent:(⋀[ℂ]^8 (LegVector 6))→ₗ[ℂ]ℂ:=
  exteriorPower.alternatingMapLinearEquiv
    ((Pi.basisFun ℂ (Fin 8)).det.compLinearMap hardSelect)

def hardBlock (u v:SixSpin)(a:Fin 4):Matrix (Fin 2) (Fin 2) ℂ:=
  fun r s=>inSpin u v a (hardPair a r) s

private def reorder:Fin 8≃Fin 2×Fin 4:=order.symm.trans (Equiv.prodComm _ _)

lemma read_matrix (u v:SixSpin):
    (Pi.basisFun ℂ (Fin 8)).toMatrix (fun j=>hardSelect (factors u v j))=
      (Matrix.blockDiagonal (hardBlock u v)).submatrix reorder reorder:=by
  ext i j
  change (if (order.symm i).1=(order.symm j).1 then
    inSpin u v (order.symm j).1
      (hardPair (order.symm i).1 (order.symm i).2) (order.symm j).2 else 0)=_
  change _ = (if (order.symm i).1=(order.symm j).1 then
    inSpin u v (order.symm i).1
      (hardPair (order.symm i).1 (order.symm i).2) (order.symm j).2 else 0)
  by_cases H:(order.symm i).1=(order.symm j).1
  · rw [if_pos H,if_pos H]
    exact congrArg (fun a => inSpin u v a
      (hardPair (order.symm i).1 (order.symm i).2) (order.symm j).2) H.symm
  · rw [if_neg H,if_neg H]

theorem actual_soft_component (u v:SixSpin):
    hardComponent (graded u v)=(bracket u 0 1)^2*(bracket v 2 3)^2:=by
  unfold hardComponent graded
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply,Module.Basis.det_apply,read_matrix,
    Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal]
  have B(a:Fin 4): (hardBlock u v a).det=
      if a.val<2 then bracket u 0 1 else bracket v 2 3:=by
    by_cases H:a.val<2
    · have X:hardBlock u v a=spinBlock u 0 1:=by ext i j;simp [hardBlock,inSpin,hardPair,H,spinBlock]
      rw [X,spinBlock_det,if_pos H]
    · have X:hardBlock u v a=spinBlock v 2 3:=by ext i j;simp [hardBlock,inSpin,hardPair,H,spinBlock]
      rw [X,spinBlock_det,if_neg H]
  rw [Fin.prod_univ_four,B,B,B,B]
  norm_num
  ring

theorem actual_soft_nonzero (u v:SixSpin)
    (hu:bracket u 0 1≠0)(hv:bracket v 2 3≠0):vertex u v≠0 := by
  intro H
  have Z:graded u v=0:=Subtype.ext H
  have R:=actual_soft_component u v
  rw [Z,map_zero] at R
  exact mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv) R.symm

lemma soft_independent (u v u' v':SixSpin)
    (a:u 0=u' 0)(b:u 1=u' 1)(c:v 2=v' 2)(d:v 3=v' 3):
    hardComponent (graded u v)=hardComponent (graded u' v') := by
  rw [actual_soft_component,actual_soft_component]
  simp [bracket,a,b,c,d]

/-- A nonzero six-point component has nonzero Cartan character.
    At z=2 the complexified Cartan weight is 1/16. It therefore
    cannot itself be an SU(4)-singlet polynomial, in a
    representation whose complexified Cartan acts as phase. -/
theorem selected_not_neutral (u v:SixSpin)
    (hu:bracket u 0 1≠0)(hv:bracket v 2 3≠0):
    phase (2:ℂ) (vertex u v)≠vertex u v := by
  rw [six_point_weight 2 (by norm_num)]
  intro H
  have A:((2:ℂ)^4)⁻¹ -1≠0:=by norm_num
  have B:(((2:ℂ)^4)⁻¹-1) • vertex u v=0:=by
    rw [sub_smul,one_smul,H,sub_self]
  exact actual_soft_nonzero u v hu hv ((smul_eq_zero.mp B).resolve_left A)

#print axioms actual_soft_component
#print axioms actual_soft_nonzero
#print axioms selected_not_neutral
end AdS5CFT4.SUSY.CoulombNonchiral
