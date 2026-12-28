import AdS5CFT4.Perturbative.MHVTwoParticleSew
import Mathlib.Tactic.NormNum
/-! # Evaluate the actual 16-dimensional exterior sewing determinant.
Reindex both coordinates and delta factors into four physical
R-flavor blocks, avoiding an unjustified fermionic permutation sign.
-/ 
noncomputable section
set_option linter.unusedSimpArgs false
namespace AdS5CFT4.Perturbative.MHVCut
open AdS5CFT4.SUSY Matrix
def pairSplit : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m:=2) (n:=2)).symm
def reorder : Fin 4 × Fin 4 ≃ Fin 16 :=
  (Equiv.prodComm (Fin 4) (Fin 4)).trans <|
  (Equiv.prodCongr (Equiv.refl _) pairSplit).trans
    ((Equiv.prodAssoc (Fin 4) (Fin 2) (Fin 2)).symm.trans
      ((Equiv.prodCongr (Equiv.prodComm (Fin 4) (Fin 2)) (Equiv.refl _)).trans
        ((Equiv.prodAssoc (Fin 2) (Fin 4) (Fin 2)).trans pack)))

theorem reorder_pack (f i : Fin 4) :
    reorder (i,f)=pack ((pairSplit i).1,f,(pairSplit i).2) := rfl

theorem pack_left (f : Fin 4) (i : Fin 2) :
    pack (0,f,i)=Fin.castAdd 8 (Ward.order (f,i)) := by
  rfl
theorem pack_right (f : Fin 4) (i : Fin 2) :
    pack (1,f,i)=Fin.natAdd 8 (Ward.order (f,i)) := by
  apply Fin.ext
  simp [pack,finProdFinEquiv,Nat.add_comm]

def B (x z a b : W) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-a 0,-a 1,a 0,a 1;
     -b 0,-b 1,b 0,b 1;
      x 0,x 1,0,0;
      0,0,z 0,z 1]

theorem split0 : pairSplit 0=(0,0) := rfl
theorem split1 : pairSplit 1=(0,1) := rfl
theorem split2 : pairSplit 2=(1,0) := rfl
theorem split3 : pairSplit 3=(1,1) := rfl

theorem column_left (x y z w a b : W) (f g : Fin 4) (i j s : Fin 2) :
    cols x y z w a b (pack (0,g,j)) (pack (s,f,i))=
    if f=g then left x y a b (pick s i) j else 0 := by
  rw [pack_left,cols,Fin.append_left]
  simp [leftCols,select,Ward.qFactors,Ward.qVector]
theorem column_right (x y z w a b : W) (f g : Fin 4) (i j s : Fin 2) :
    cols x y z w a b (pack (1,g,j)) (pack (s,f,i))=
    if f=g then right z w a b (pick s i) j else 0 := by
  rw [pack_right,cols,Fin.append_right]
  simp [rightCols,select,Ward.qFactors,Ward.qVector]

theorem actual_block (x y z w a b : W) :
    ((Pi.basisFun ℂ (Fin 16)).toMatrix (cols x y z w a b)).submatrix reorder reorder=
    Matrix.blockDiagonal (fun _ : Fin 4=>B x z a b) := by
  ext ii jj
  rcases ii with ⟨i,f⟩
  rcases jj with ⟨j,g⟩
  simp only [Matrix.submatrix_apply,Module.Basis.toMatrix_apply,
    Pi.basisFun_repr,LinearEquiv.refl_apply,reorder_pack,Matrix.blockDiagonal_apply]
  fin_cases j <;>fin_cases i <;>
    simp [split0,split1,split2,split3,column_left,column_right,
      left,right,pick,B]
  all_goals
    by_cases Q : f=g <;>simp [Q]

def angle (u v : W) : ℂ := u 0*v 1-u 1*v 0

theorem block_det (x z a b : W) : (B x z a b).det=angle a b*angle x z := by
  rw [Matrix.det_succ_row_zero]
  norm_num [B,Matrix.det_fin_three,Fin.sum_univ_succ,angle,Fin.succAbove]
  ring

theorem actual_state_sum (x y z w a b : W) :
    coefficient x y z w a b=(angle a b)^4*(angle x z)^4 := by
  rw [readout_det,←Matrix.det_submatrix_equiv_self reorder,actual_block,
    Matrix.det_blockDiagonal]
  simp [block_det,Fin.prod_univ_succ]
  ring

end AdS5CFT4.Perturbative.MHVCut
#print axioms AdS5CFT4.Perturbative.MHVCut.actual_state_sum
