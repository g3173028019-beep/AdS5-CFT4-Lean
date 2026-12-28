import AdS5CFT4.Localization.BPSTClifford
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Matrix.Normed
/-! # Actual derivatives of the AdS₅ dilatino kernel
All derivatives are on the open Euclidean Poincaré patch. No boundary
coincident-point distribution is asserted. The derivative of the
Clifford numerator is included, not just the derivative of its norm. -/
open Matrix Real
open scoped BigOperators Matrix.Norms.Elementwise
noncomputable section
namespace AdS5CFT4.Localization.BPSTDiracGradient
open BPSTConnection BPSTClifford
def f (z:ℝ) (q:X):=z^(7/2:ℝ)/(D z q)^4
def c (z:ℝ) (q:X):= -8*f z q/D z q
def kernel (z:ℝ) (q:X):Mat:=f z q •Y z q
theorem dz {z:ℝ} (h:0<z) (q:X):
    HasDerivAt (fun s ↦f s q) (7*f z q/(2*z)+c z q*z) z := by
  have A:=Real.hasDerivAt_rpow_const (p:=7/2) (Or.inl h.ne')
  have B : HasDerivAt (fun s ↦D s q) (2*z) z := by
    simpa [D] using (((hasDerivAt_id' z).pow 2).const_add (n2 q))
  apply (A.div (B.pow 4) (pow_ne_zero _ (dpos h _).ne')).congr_deriv
  change (7/2*z^(7/2-1:ℝ)*D z q^4-z^(7/2:ℝ)*(4*D z q^3*(2*z)))/(D z q^4)^2=_
  rw [Real.rpow_sub_one h.ne'];unfold c f;field_simp [h.ne',(dpos h _).ne'] <;>ring
theorem dx {z:ℝ} (h:0<z) (q:X) (i:Fin 4):
    HasDerivAt (fun t ↦f z (shift q i t)) (c z q*q i) 0 := by
  have B : HasDerivAt (fun t ↦ D z (shift q i t)) (2*q i) 0 := by
    simp_rw [shift_D]
    convert! ((((hasDerivAt_id' (0:ℝ)).const_mul (2*q i)).const_add (D z q)).add ((hasDerivAt_id' (0:ℝ)).pow 2)) using 1 <;>simp [Pi.add_apply,Pi.pow_apply]
  have Z : shift q i 0=q := by ext j;simp [shift]
  apply ((hasDerivAt_const (0:ℝ) (z^(7/2:ℝ))).div (B.pow 4) (by change D z (shift q i 0)^4≠0;rw [Z];exact pow_ne_zero _ (dpos h _).ne')).congr_deriv
  simp only [Z,Pi.pow_apply,Nat.cast_ofNat,zero_mul,zero_sub];unfold c f;field_simp [(dpos h _).ne'] <;>ring
def dzMat (F:ℝ→X→Mat) (z:ℝ) (q:X) : Mat := fun i j ↦ deriv (fun t:ℝ ↦F t q i j) z
def dxMat (F:ℝ→X→Mat) (z:ℝ) (q:X) (l:Fin 4) : Mat := fun i j ↦deriv (fun t:ℝ ↦F z (shift q l t) i j) 0
theorem actual_z {z:ℝ} (h:0<z) (q:X) :
    dzMat kernel z q=f z q •gz+(7*f z q/(2*z)+c z q*z) •Y z q := by
  ext i j
  have B : HasDerivAt (fun t:ℝ ↦Y t q i j) (gz i j) z := by
    simpa only [Y,Matrix.add_apply,Matrix.smul_apply,one_smul] using (((hasDerivAt_id' z).smul_const (gz i j)).add_const (lin q i j))
  exact ((dz h q).smul B).deriv
theorem actual_x {z:ℝ} (h:0<z) (q:X) (l:Fin 4) :
    dxMat kernel z q l=f z q •g l+(c z q*q l) •Y z q := by
  ext i j
  have Z : shift q l 0=q := by ext k;simp [shift]
  have B : HasDerivAt (fun t:ℝ ↦Y z (shift q l t) i j) (g l i j) 0 := by
    simp_rw [shiftY]
    simpa only [Matrix.add_apply,Matrix.smul_apply,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (g l i j)).const_add (Y z q i j))
  have H:=((dx h q l).smul B).deriv
  change dxMat kernel z q l i j=f z (shift q l 0) •g l i j+(c z q*q l) •Y z (shift q l 0) i j at H
  simpa only [Z,Matrix.add_apply,Matrix.smul_apply] using H
#print axioms actual_z
#print axioms actual_x
end AdS5CFT4.Localization.BPSTDiracGradient


