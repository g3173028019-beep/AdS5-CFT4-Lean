import AdS5CFT4.SUSY.CoulombMassiveWard
import AdS5CFT4.SUSY.CoulombMassivePairDet
import AdS5CFT4.SUSY.MHVComponent
/-! Selected physical scalar component of the nonchiral
4-leg massive source superamplitude: retain all four
little-group Grassmann labels on two legs (top scalar),
and zero all odd coordinates on the two remaining legs
(bottom scalar). Actual exterior top coefficient equals
the product of the two measured 4-spinor determinants.
Our ordering by chirality then leg then little index
differs from leg-then-chirality by a 2×2 even exchange.
The source superfield vacuum and top-state convention
is as in Dennen--Huang--Siegel 0910.2688 §3--4.
-/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.CoulombHelicity
open AdS5CFT4.SUSY.TensorSpin
variable {n:ℕ}

def twoSlot(r t:Fin n)(i:Fin 2):Fin n:=if i=0 then r else t
def colOrder:Fin 2×Fin 2≃Fin 4:=finProdFinEquiv
def selectScalar(r t:Fin n):Legs n→ₗ[ℂ](Fin 8→ℂ) where
 toFun w j:=w (twoSlot r t (colOrder.symm (factorOrder.symm j).2).1,
                (factorOrder.symm j).1,(colOrder.symm (factorOrder.symm j).2).2)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def deltaGrade(L:Frames n):⋀[ℂ]^8 (Legs n):=exteriorPower.ιMulti ℂ 8 (factors L)
def scalarRead(r t:Fin n):(⋀[ℂ]^8 (Legs n))→ₗ[ℂ]ℂ:=
 exteriorPower.alternatingMapLinearEquiv ((Pi.basisFun ℂ (Fin 8)).det.compLinearMap (selectScalar r t))
lemma joined_col(L T:Lambda)(a j:Fin 4):joined L T a j=
 (if (colOrder.symm j).1=0 then L a (colOrder.symm j).2 else T a (colOrder.symm j).2):=by
 fin_cases j <;>rfl
def reorder:Fin 8≃Fin 4×Fin 2:=factorOrder.symm.trans (Equiv.prodComm _ _)
theorem actual_readout_matrix(L:Frames n)(r t:Fin n):
 (Pi.basisFun ℂ (Fin 8)).toMatrix (fun j=>(selectScalar r t) (factors L j))=
 (Matrix.blockDiagonal (fun s:Fin 2=>(joined (L s r) (L s t))ᵀ)).submatrix reorder reorder:=by
 ext i j
 change (if (factorOrder.symm i).1=(factorOrder.symm j).1 then
  L (factorOrder.symm j).1 (twoSlot r t (colOrder.symm (factorOrder.symm i).2).1)
   (factorOrder.symm j).2 (colOrder.symm (factorOrder.symm i).2).2 else 0)=_
 rw [Matrix.submatrix_apply,Matrix.blockDiagonal_apply]
 by_cases H:(factorOrder.symm i).1=(factorOrder.symm j).1
 · simp [reorder,H,joined_col,twoSlot]
   split <;>rfl
 · simp [reorder,H]
theorem actual_scalar_numerator(L:Frames n)(p:Fin n→Momentum6)(H:framesPhysical L p)
 (r t:Fin n):
 scalarRead r t (deltaGrade L)=((sq6 (add6 (p r) (p t)):ℂ))^2:=by
 unfold scalarRead deltaGrade
 rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,AlternatingMap.compLinearMap_apply,
   Module.Basis.det_apply,actual_readout_matrix,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal]
 simp [Matrix.det_transpose,actual_pair_dets L p H]

def treeGrade(L:Frames 4)(p:Fin 4→Momentum6):⋀[ℂ]^8 (Legs 4):=
 (-Complex.I/((sInv p:ℂ)*(tInv p:ℂ))) • deltaGrade L
theorem grade_coe(L:Frames 4)(p:Fin 4→Momentum6):
 (treeGrade L p:Poly 4)=sourceTree L p:=rfl
theorem actual_ordered_scalar_tree(L:Frames 4)(p:Fin 4→Momentum6)(H:framesPhysical L p)
 (S:sInv p≠0)(T:tInv p≠0):
 scalarRead 0 1 (treeGrade L p)= -Complex.I*(sInv p:ℂ)/(tInv p:ℂ):=by
 unfold treeGrade
 rw [map_smul,actual_scalar_numerator L p H]
 change (-Complex.I/((sInv p:ℂ)*(tInv p:ℂ)))*(sInv p:ℂ)^2=_
 have S':(sInv p:ℂ)≠0:=by exact_mod_cast S
 have T':(tInv p:ℂ)≠0:=by exact_mod_cast T
 field_simp [S',T']
#print axioms actual_scalar_numerator
#print axioms grade_coe
#print axioms actual_ordered_scalar_tree
end AdS5CFT4.SUSY.CoulombHelicity
