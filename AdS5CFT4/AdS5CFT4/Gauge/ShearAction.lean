import AdS5CFT4.Gauge.ShearGeometry
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Fixed-volume shear, actual source pairing and radial canonical momentum

There is no scalar-normalisation input: the shear Hessian follows from the five-
dimensional Einstein–Hilbert density. We check its angular-polarization
normalization and Gibbons–Hawking independence (in radial gauge) separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearGeometry
open scoped BigOperators
open Real

def metricAt (L z : ℝ) (P : Jet) : Matrix I I ℝ := Matrix.diagonal fun i => (L/z)^2*rel P i
theorem determinant (L z : ℝ) (P : Jet) (hb : P.b≠0) :
    (metricAt L z P).det=(L/z)^10 := by
  simp only [metricAt,Matrix.det_diagonal,Fin.prod_univ_succ,rel,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  field_simp [hb]
theorem density_measure {L z : ℝ} (hL : 0<L) (hz : 0<z) (P : Jet) (hb : P.b≠0) :
    √((metricAt L z P).det)=(L/z)^5 := by
  rw [determinant _ _ _ hb,show (L/z)^10=((L/z)^5)^2 by ring,
    Real.sqrt_sq (by positivity)]

/-- K for the inward normal (z/L)∂z; the outward result has opposite sign. -/
def traceK (L z : ℝ) (P : Jet) := z/L*(∑ j : Fin 4, D P 4 j.castSucc)

theorem traceK_fixed {L z : ℝ} (hz : 0<z) (P : Jet) (hw : P.w= -1/z) :
    traceK L z P = -4/L := by
  norm_num [traceK,Fin.sum_univ_four,D,sgn,ph,hw]
  field_simp [hz.ne']; ring

def rotation : Matrix (Fin 2) (Fin 2) ℝ := (1/(√2:ℝ)) • !![1,1;-1,1]
def diagonalMode : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
def shearMode : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]

theorem polarisation_rotation :
    rotation.transpose*rotation=1 ∧ rotation.transpose*diagonalMode*rotation=shearMode := by
  have h : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotation,diagonalMode,shearMode,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,
      Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : 0<(2:ℝ))] <;> nlinarith

/-- Half-metric source coupling gives exactly one T₁₂, not two. -/
theorem source_pairing (T : Matrix (Fin 2) (Fin 2) ℝ) (hs : T 0 1=T 1 0) :
    (1/2:ℝ)*(∑ i : Fin 2, ∑ j : Fin 2, T i j*shearMode i j)=T 0 1 := by
  norm_num [shearMode,Fin.sum_univ_two,←hs]; ring

/-- The physical radial momentum is the derivative of the original
Einstein density with respect to the radial shear derivative P.pz. -/
def canonical (L G z : ℝ) (P : Jet) (v : ℝ) :=
  deriv (fun w => actionDensity L G z {P with pz := w}) v

theorem canonical_eq {L G z : ℝ} (hL : 0<L) (hg : 0<G) (hz : 0<z)
    (P : Jet) (hb : 0<P.b) (hw : P.w = -1/z) (hv : P.v=1/z^2) (v : ℝ) :
    canonical L G z P v = L^3/(16*π*G)*(v/z^3) := by
  have eq : (fun w => actionDensity L G z {P with pz := w}) =
      fun w => L^3/(32*π*G)/z^3*(P.pt^2+P.pu^2+w^2)+(-((L/z)^5)/(16*π*G)*(-8/L^2)) := by
    funext w
    have S := quadratic_density hL hg hz {P with pz:=w} hb hw hv
    dsimp only [gradSq] at S
    linear_combination S
  rw [canonical,eq]
  have h := ((((hasDerivAt_pow 2 v).const_add (P.pt^2+P.pu^2)).const_mul
    (L^3/(32*π*G)/z^3)).add_const (-((L/z)^5)/(16*π*G)*(-8/L^2))).deriv
  rw [h]; norm_num; ring

#print axioms determinant
#print axioms polarisation_rotation
#print axioms canonical_eq
end AdS5CFT4.Gauge.ShearGeometry
