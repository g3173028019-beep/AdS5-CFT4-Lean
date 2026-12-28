import AdS5CFT4.SUSY.MHVComponent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
/-! # Actual four-flavor Berezin state sum on the two-particle MHV cut.
The two four-point tree supercharge deltas share internal Grassmann
variables, with opposite sign on left outgoing internal spinors.
Their ordered product is a sixteen-form. Project to the two integrated
internal legs and the actual negative helicity gluons 1 and 3, then
extract its top exterior coefficient. One negative gluon on each side
requires the genuine supermultiplet sewing, not just a pure-gluon cut.
-/ 
noncomputable section
namespace AdS5CFT4.Perturbative.MHVCut
open AdS5CFT4.SUSY Matrix
abbrev W := Weyl
abbrev CutV := Fin 16 → ℂ

def left (x y a b : W) : Fin 6 → W := ![x,y,0,0,-a,-b]
def right (z w a b : W) : Fin 6 → W := ![0,0,z,w,a,b]

/-- Internal legs a,b first (each flavor and both leg slots), then
external negative gluons 1,3 in their corresponding four flavors. -/
def pack : Fin 2 × (Fin 4 × Fin 2) ≃ Fin 16 :=
  (Equiv.prodCongr (Equiv.refl _) Ward.order).trans finProdFinEquiv

def pick : Fin 2 → Fin 2 → Fin 6 := ![![4,5],![0,2]]

def select : Ward.LegVector 6 →ₗ[ℂ] CutV where
  toFun w j := w (pick (pack.symm j).1 (pack.symm j).2.2,(pack.symm j).2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def leftCols (x y a b : W) : Fin 8 → CutV := select ∘ Ward.qFactors (left x y a b)
def rightCols (z w a b : W) : Fin 8 → CutV := select ∘ Ward.qFactors (right z w a b)
def cols (x y z w a b : W) : Fin 16 → CutV :=
  Fin.append (leftCols x y a b) (rightCols z w a b)

def cutGrade (x y z w a b : W) : ⋀[ℂ]^16 CutV :=
  exteriorPower.ιMulti ℂ 16 (cols x y z w a b)

/-- This is the original product of the two physical eight-forms under
the Grassmann identification, not a postulated determinant numerator. -/
theorem actual_sewn_product (x y z w a b : W) :
    (cutGrade x y z w a b : ExteriorAlgebra ℂ CutV)=
    ExteriorAlgebra.map select (Ward.delta8 (left x y a b))*
    ExteriorAlgebra.map select (Ward.delta8 (right z w a b)) := by
  unfold cutGrade Ward.delta8
  rw [ExteriorAlgebra.map_apply_ιMulti,ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.ιMulti_mul_ιMulti]
  rfl

def topReadout : (⋀[ℂ]^16 CutV) →ₗ[ℂ] ℂ :=
  exteriorPower.alternatingMapLinearEquiv (Pi.basisFun ℂ (Fin 16)).det

def coefficient (x y z w a b : W) : ℂ := topReadout (cutGrade x y z w a b)

theorem readout_det (x y z w a b : W) :
    coefficient x y z w a b=
    ((Pi.basisFun ℂ (Fin 16)).toMatrix (cols x y z w a b)).det := by
  unfold coefficient topReadout cutGrade
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,Module.Basis.det_apply]

end AdS5CFT4.Perturbative.MHVCut
#print axioms AdS5CFT4.Perturbative.MHVCut.actual_sewn_product
#print axioms AdS5CFT4.Perturbative.MHVCut.readout_det
