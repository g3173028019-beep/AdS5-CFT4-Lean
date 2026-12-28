import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! # Coupled extremal RN5 helical vector mass pencil
For now the actual linearized AdS2 equations are the explicit
quadratic truncation input of Nakamura–Ooguri–Park, arXiv:0911.0679
(v3 equations 3.8–3.10, Einstein–Maxwell normalization −F²/4).
Use signed helicity k, electric magnitude E, CS coefficient α.
The second amplitude is the curl of the dual KK field strength,
not an extra unmixed Maxwell polarization. No full exterior/QNM
stability conclusion follows merely from this IR pencil. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelical
open Real Matrix
def cs(E α k:ℝ):ℝ:=4*α*E*k
def rawPencil(E α k m:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![m-k^2-cs E α k,E;E*m,m-k^2]
def symMass(E α k:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![k^2+cs E α k+E^2,-E*k;-E*k,k^2]
def polynomial(E α k m:ℝ):ℝ:=(m-k^2-cs E α k)*(m-k^2)-E^2*m
def traceMass(E α k:ℝ):ℝ:=2*k^2+cs E α k+E^2
def discriminant(E α k:ℝ):ℝ:=(cs E α k+E^2)^2+4*E^2*k^2
def lowerMass(E α k:ℝ):ℝ:=(traceMass E α k-sqrt (discriminant E α k))/2
def upperMass(E α k:ℝ):ℝ:=(traceMass E α k+sqrt (discriminant E α k))/2
theorem raw_det (E α k m:ℝ):(rawPencil E α k m).det=polynomial E α k m:=by
  rw [rawPencil,Matrix.det_fin_two]
  simp [polynomial];ring
theorem canonical_det (E α k m:ℝ):((m•(1:Matrix (Fin 2) (Fin 2) ℝ))-symMass E α k).det=polynomial E α k m:=by
  rw [symMass,Matrix.det_fin_two]
  simp [polynomial,Matrix.smul_apply,Matrix.one_apply,Matrix.sub_apply];ring
/-- B=K+E f removes the generalized derivative coupling in the
second raw equation. B/k is the canonical second amplitude for
nonzero spatial momentum. The transformation is invertible. -/
theorem triangular_reduction {E α k m f g:ℝ}(K:k≠0):
    ((m-k^2-cs E α k)*f+E*(k*g-E*f)=0 ∧ E*m*f+(m-k^2)*(k*g-E*f)=0) ↔
      ((m-k^2-cs E α k-E^2)*f+E*k*g=0 ∧ E*k*f+(m-k^2)*g=0):=by
  have A:(m-k^2-cs E α k)*f+E*(k*g-E*f)=(m-k^2-cs E α k-E^2)*f+E*k*g:=by ring
  have B:E*m*f+(m-k^2)*(k*g-E*f)=k*(E*k*f+(m-k^2)*g):=by ring
  rw [A,B,mul_eq_zero]
  simp [K]
theorem transformation_onto {E k f b:ℝ}(K:k≠0):k*((b+E*f)/k)-E*f=b:=by field_simp [K];ring
theorem discriminant_nonneg(E α k:ℝ):0≤discriminant E α k:=by unfold discriminant;positivity
theorem mass_order(E α k:ℝ):lowerMass E α k≤upperMass E α k:=by
  unfold lowerMass upperMass
  linarith [sqrt_nonneg (discriminant E α k)]
theorem mass_factor(E α k m:ℝ):
    polynomial E α k m=(m-lowerMass E α k)*(m-upperMass E α k):=by
  unfold polynomial lowerMass upperMass traceMass
  ring_nf
  have D:=sq_sqrt (discriminant_nonneg E α k)
  unfold discriminant at D ⊢
  linear_combination D/4
theorem true_mass_roots(E α k m:ℝ):
    (rawPencil E α k m).det=0↔m=lowerMass E α k∨m=upperMass E α k:=by
  rw [raw_det,mass_factor,mul_eq_zero,sub_eq_zero,sub_eq_zero]
theorem homogeneous_roots(E α m:ℝ):(rawPencil E α 0 m).det=0↔m=0∨m=E^2:=by
  rw [raw_det]
  have H:polynomial E α 0 m=m*(m-E^2):=by unfold polynomial cs;ring
  rw [H,mul_eq_zero,sub_eq_zero]
/-- Bottom-right principal entry of the shifted canonical symmetric
matrix is strictly positive for b>0; positivity of its determinant
therefore implies a strictly positive BF gap. -/
def shiftedDet(E α k b:ℝ):ℝ:=(k^2+b)*(k^2+cs E α k+b)+E^2*b
theorem shifted_det (E α k b:ℝ):polynomial E α k (-b)=shiftedDet E α k b:=by unfold polynomial shiftedDet;ring
theorem strict_shifted_mass {E α k b:ℝ}(B:0<b)(D:0<shiftedDet E α k b):
    -b<lowerMass E α k :=by
  let p:=k^2+cs E α k+E^2+b
  let q:=k^2+b
  have qpos:0<q:=by unfold q;positivity
  have F:p*q-E^2*k^2=shiftedDet E α k b:=by unfold p q shiftedDet;ring
  have ppos:0<p:=by
    by_contra! H
    have J:=mul_nonpos_of_nonpos_of_nonneg H qpos.le
    nlinarith [mul_nonneg (sq_nonneg E) (sq_nonneg k)]
  have G:0<traceMass E α k+2*b:=by unfold traceMass;unfold p at ppos;unfold q at qpos;linarith
  have J:(traceMass E α k+2*b)^2-discriminant E α k=4*shiftedDet E α k b:=by
    unfold traceMass discriminant shiftedDet;ring
  have K:(sqrt (discriminant E α k))^2=(discriminant E α k):=sq_sqrt (discriminant_nonneg E α k)
  have S: sqrt (discriminant E α k)<traceMass E α k+2*b:=by
    by_contra! Z
    have P:=mul_nonneg (sub_nonneg.mpr Z) (add_nonneg (sqrt_nonneg (discriminant E α k)) G.le)
    nlinarith
  unfold lowerMass
  linarith
theorem negative_shifted_mass {E α k b:ℝ}(D:shiftedDet E α k b<0):
    lowerMass E α k< -b:=by
  have F:=mass_factor E α k (-b)
  rw [shifted_det] at F
  by_contra! P
  have K:=mass_order E α k
  have S: -b-lowerMass E α k≤0:=sub_nonpos.mpr P
  have T: -b-upperMass E α k≤0:=sub_nonpos.mpr (P.trans K)
  have J:=mul_nonneg_of_nonpos_of_nonpos S T
  linarith
#print axioms triangular_reduction
#print axioms canonical_det
#print axioms true_mass_roots
#print axioms strict_shifted_mass
#print axioms negative_shifted_mass
end AdS5CFT4.Gauge.RNHelical
