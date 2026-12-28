import AdS5CFT4.Perturbative.HodgesSoftEntries
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Physical reduced Hodges matrix keeping any given
hard label embedding and the additional soft leg. Exact
left/right diagonal row-column scaling (ε²,ε) removes
the entire soft singular order ε⁻³. At ε=0 the actual
scaled matrix is block upper triangular, with the
original hard reduced block and the negative soft
scalar on its diagonal. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HodgesSoft
open Matrix Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual MHVSoft
open scoped BigOperators
variable {n m:ℕ}

def fullLabel (keep:Fin m↪Fin n):Fin m⊕Unit→Fin (n+1):=
  Sum.elim (fun i=>(keep i).castSucc) (fun _=>Fin.last n)
def rawReduced(d:Data n)(keep:Fin m↪Fin n)(ε:ℂ):Matrix (Fin m⊕Unit) (Fin m⊕Unit) ℂ:=
  fun i j=>fullEntry d ε (fullLabel keep i) (fullLabel keep j)
def hardBlock(d:Data n)(keep:Fin m↪Fin n):Matrix (Fin m) (Fin m) ℂ:=
  fun i j=>hodgesEntry d.u d.v d.x d.y (keep i) (keep j)

def hardCorrected(d:Data n)(keep:Fin m↪Fin n)(ε:ℂ):Matrix (Fin m) (Fin m) ℂ:=
  fun i j=>hardEntry d ε (keep i) (keep j)-
    (if i=j then ε*ratioR d ε (keep i)*refWeight d.s d.x d.y/refWeight (d.u (keep i)) d.x d.y else 0)

def upperB(d:Data n)(keep:Fin m↪Fin n)(ε:ℂ):Matrix (Fin m) Unit ℂ:=
  fun i _=>ratioR d ε (keep i)
def lowerC(d:Data n)(keep:Fin m↪Fin n)(ε:ℂ):Matrix Unit (Fin m) ℂ:=
  fun _ j=>ε*ratioL d ε (keep j)
def bottomD(d:Data n)(ε:ℂ):Matrix Unit Unit ℂ:=fun _ _=>diagSoft d ε

def scaledReduced(d:Data n)(keep:Fin m↪Fin n)(ε:ℂ):Matrix (Fin m⊕Unit) (Fin m⊕Unit) ℂ:=
  Matrix.fromBlocks (hardCorrected d keep ε) (upperB d keep ε) (lowerC d keep ε) (bottomD d ε)

def rowScale(m:ℕ)(ε:ℂ):Fin m⊕Unit→ℂ:=Sum.elim (fun _=>1) (fun _=>ε^2)
def colScale(m:ℕ)(ε:ℂ):Fin m⊕Unit→ℂ:=Sum.elim (fun _=>1) (fun _=>ε)

theorem actual_row_col_scaling(d:Data n)(keep:Fin m↪Fin n)(ε:ℂ)(E:ε≠0):
    scaledReduced d keep ε=
      diagonal (rowScale m ε)*rawReduced d keep ε*diagonal (colScale m ε):=by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      simp only [scaledReduced,fromBlocks_apply₁₁,rowScale,colScale,Sum.elim_inl,one_mul,mul_one,rawReduced,fullLabel,
        hardCorrected,actual_hard_hard d _ E,keep.injective.eq_iff]
    | inr j=>
      simp only [scaledReduced,fromBlocks_apply₁₂,upperB,rowScale,colScale,Sum.elim_inl,Sum.elim_inr,
        one_mul,rawReduced,fullLabel,actual_mixed_R d _ E]
      field_simp [E]
  | inr i=>
    cases j with
    | inl j=>
      simp only [scaledReduced,fromBlocks_apply₂₁,lowerC,rowScale,colScale,Sum.elim_inl,Sum.elim_inr,
        mul_one,rawReduced,fullLabel,actual_mixed_L d _ E]
      field_simp [E]
    | inr j=>
      simp only [scaledReduced,fromBlocks_apply₂₂,bottomD,rowScale,colScale,Sum.elim_inr,
        rawReduced,fullLabel,actual_soft_soft d _ E]
      field_simp [E]

theorem actual_scaled_det(d:Data n)(keep:Fin m↪Fin n)(ε:ℂ)(E:ε≠0):
    (scaledReduced d keep ε).det=ε^3*(rawReduced d keep ε).det:=by
  rw [actual_row_col_scaling d keep ε E,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  simp [rowScale,colScale,Fintype.prod_sum_type]
  ring

theorem dotted_zero(d:Data n):dotted d 0=d.v:=hardDotted_zero _ _ _ _ _ _
theorem hardCorrected_zero(d:Data n)(keep:Fin m↪Fin n):
    hardCorrected d keep 0=hardBlock d keep:=by
  ext i j
  simp [hardCorrected,hardEntry,hardBlock,dotted_zero]

theorem actual_scaled_at_zero(d:Data n)(keep:Fin m↪Fin n):
    scaledReduced d keep 0=Matrix.fromBlocks (hardBlock d keep) (upperB d keep 0) 0 (bottomD d 0):=by
  unfold scaledReduced
  rw [hardCorrected_zero]
  have C:lowerC d keep 0=0:=by ext i j;simp [lowerC]
  rw [C]

theorem determinant_at_zero(d:Data n)(keep:Fin m↪Fin n):
    (scaledReduced d keep 0).det= -(softWeight d.u d.v d.s d.t d.x d.y)*(hardBlock d keep).det:=by
  rw [actual_scaled_at_zero,Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique (bottomD d 0)]
  simp [bottomD,diagSoft,dotted_zero]
  ring

#print axioms actual_scaled_det
#print axioms determinant_at_zero
end AdS5CFT4.Perturbative.HodgesSoft
