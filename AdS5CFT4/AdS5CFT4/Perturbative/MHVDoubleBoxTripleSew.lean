import AdS5CFT4.Perturbative.MHVTwoParticleDet
/-! Three actual four-point MHV tree deltas on the iterated planar
two-particle s-cut. Internal momentum pairs (a,b),(c,d) each connect
adjacent trees. The component with external gluons 1,3 negative and
all four internal supermultiplets summed is a true degree-24
exterior coefficient with four independent R-flavor blocks. 
The physical inputs are the 4d MHV tree Grassmann factor and cut
state-sum prescription. No loop integrand assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxSew
open AdS5CFT4.SUSY Matrix MHVCut

abbrev CV := Fin 24 → ℂ
abbrev S := Fin 3 × Fin 2
def leftTree (x y a b : W) : Fin 8 → W := ![x,y,0,0,-a,-b,0,0]
def midTree (a b c d : W) : Fin 8 → W := ![0,0,0,0,a,b,-c,-d]
def rightTree (z w c d : W) : Fin 8 → W := ![0,0,z,w,0,0,c,d]
def trees (x y z w a b c d : W) : Fin 3 → Fin 8 → W :=
  ![leftTree x y a b, midTree a b c d,rightTree z w c d]

def pack : Fin 3 × (Fin 4 × Fin 2) ≃ Fin 24 :=
  (Equiv.prodCongr (Equiv.refl _) Ward.order).trans finProdFinEquiv
def pick : Fin 3 → Fin 2 → Fin 8 := ![![4,5],![6,7],![0,2]]
def select : Ward.LegVector 8 →ₗ[ℂ] CV where
  toFun w j := w (pick (pack.symm j).1 (pack.symm j).2.2,(pack.symm j).2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cols (x y z w a b c d : W) : Fin 24 → CV :=
  Fin.append (select ∘ Ward.qFactors (leftTree x y a b))
    (Fin.append (select ∘ Ward.qFactors (midTree a b c d))
       (select ∘ Ward.qFactors (rightTree z w c d)))
def cutGrade (x y z w a b c d : W) : ⋀[ℂ]^24 CV :=
  exteriorPower.ιMulti ℂ 24 (cols x y z w a b c d)

theorem literal_three_tree_product (x y z w a b c d : W) :
    (cutGrade x y z w a b c d : ExteriorAlgebra ℂ CV)=
      ExteriorAlgebra.map select (Ward.delta8 (leftTree x y a b))*
       (ExteriorAlgebra.map select (Ward.delta8 (midTree a b c d))*
        ExteriorAlgebra.map select (Ward.delta8 (rightTree z w c d))) := by
  unfold cutGrade Ward.delta8
  simp only [ExteriorAlgebra.map_apply_ιMulti,ExteriorAlgebra.ιMulti_mul_ιMulti]
  rfl

def topReadout : (⋀[ℂ]^24 CV) →ₗ[ℂ] ℂ :=
  exteriorPower.alternatingMapLinearEquiv (Pi.basisFun ℂ (Fin 24)).det
def coefficient (x y z w a b c d : W) : ℂ :=
  topReadout (cutGrade x y z w a b c d)
theorem actual_det (x y z w a b c d : W) :
    coefficient x y z w a b c d=
      ((Pi.basisFun ℂ (Fin 24)).toMatrix (cols x y z w a b c d)).det := by
  unfold coefficient topReadout cutGrade
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,Module.Basis.det_apply]

def reorder : S × Fin 4 ≃ Fin 24 :=
  ((Equiv.prodAssoc (Fin 3) (Fin 2) (Fin 4)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm (Fin 2) (Fin 4)))).trans pack

theorem reorder_pack (i : S) (f : Fin 4) : reorder (i,f)=pack (i.1,f,i.2) := rfl
theorem pack_left (f : Fin 4) (i : Fin 2) :
    pack (0,f,i)=Fin.castAdd 16 (Ward.order (f,i)) := rfl
theorem pack_mid (f : Fin 4) (i : Fin 2) :
    pack (1,f,i)=Fin.natAdd 8 (Fin.castAdd 8 (Ward.order (f,i))) := by
  apply Fin.ext
  simp [pack,finProdFinEquiv,Nat.add_comm]
theorem pack_right (f : Fin 4) (i : Fin 2) :
    pack (2,f,i)=Fin.natAdd 8 (Fin.natAdd 8 (Ward.order (f,i))) := by
  apply Fin.ext
  simp [pack,finProdFinEquiv,Nat.add_comm]
  omega

def B (x y z w a b c d : W) : Matrix S S ℂ :=
  fun i j=>trees x y z w a b c d j.1 (pick i.1 i.2) j.2

theorem column (x y z w a b c d : W) (f g : Fin 4) (i j : Fin 2) (s t : Fin 3) :
    cols x y z w a b c d (pack (t,g,j)) (pack (s,f,i))=
      if f=g then trees x y z w a b c d t (pick s i) j else 0 := by
  fin_cases t
  · change cols x y z w a b c d (pack (0,g,j)) (pack (s,f,i))=
      if f=g then trees x y z w a b c d 0 (pick s i) j else 0
    rw [pack_left,cols,Fin.append_left]
    simp [select,Ward.qFactors,Ward.qVector,trees]
  · change cols x y z w a b c d (pack (1,g,j)) (pack (s,f,i))=
      if f=g then trees x y z w a b c d 1 (pick s i) j else 0
    rw [pack_mid,cols,Fin.append_right,Fin.append_left]
    simp [select,Ward.qFactors,Ward.qVector,trees]
  · change cols x y z w a b c d (pack (2,g,j)) (pack (s,f,i))=
      if f=g then trees x y z w a b c d 2 (pick s i) j else 0
    rw [pack_right,cols,Fin.append_right,Fin.append_right]
    simp [select,Ward.qFactors,Ward.qVector,trees]
theorem actual_blocks (x y z w a b c d : W) :
    ((Pi.basisFun ℂ (Fin 24)).toMatrix (cols x y z w a b c d)).submatrix reorder reorder=
      Matrix.blockDiagonal (fun _ : Fin 4=>B x y z w a b c d) := by
  ext ii jj
  rcases ii with ⟨i,f⟩
  rcases jj with ⟨j,g⟩
  simp only [Matrix.submatrix_apply,Module.Basis.toMatrix_apply,
    Pi.basisFun_repr,reorder_pack,Matrix.blockDiagonal_apply,column,B]

theorem coefficient_blocks (x y z w a b c d : W) :
    coefficient x y z w a b c d = (B x y z w a b c d).det ^ 4 := by
  rw [actual_det,←Matrix.det_submatrix_equiv_self reorder,actual_blocks,Matrix.det_blockDiagonal]
  simp

end AdS5CFT4.Perturbative.DoubleBoxSew
#print axioms AdS5CFT4.Perturbative.DoubleBoxSew.literal_three_tree_product
#print axioms AdS5CFT4.Perturbative.DoubleBoxSew.coefficient_blocks
