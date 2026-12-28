import AdS5CFT4.Gauge.TensorHorizonFrobenius
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! Exact all-level Matsubara horizon obstruction determinant. Its
κ=k² dependence is affine and the coefficient matrix is lower
bidiagonal with diagonal −1. Therefore the nth determinant has
exact degree n (including algebraic multiplicities), not a guessed
pattern from the first pole-skipping point. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex Real PowerSeries
open scoped PowerSeries
def horizonQ (n:ℕ):ℂ:=-(2:ℂ)*(n:ℂ)
def hMatrix (n:ℕ) (κ:ℂ):Matrix (Fin n) (Fin n) ℂ:=
  fun i j=>coeff i (residual (horizonQ n) κ (monomial j 1))
def kMatrix (n:ℕ):Matrix (Fin n) (Fin n) ℂ:=
  fun i j=>(if i.val=j.val+1 then 1 else 0)-(if i=j then 1 else 0)
theorem residual_affine (q κ:ℂ) (Y:ℂ⟦X⟧):
    residual q κ Y=residual q 0 Y+C κ*((X-1)*Y):=by
  unfold residual lowerOp seriesR
  simp only [map_sub,sub_zero,map_zero,zero_mul,add_zero]
  ring
theorem hMatrix_affine (n:ℕ) (κ:ℂ):hMatrix n κ=κ•kMatrix n+hMatrix n 0:=by
  ext i j
  change coeff i (residual (horizonQ n) κ (monomial j 1))=
    κ*kMatrix n i j+coeff i (residual (horizonQ n) 0 (monomial j 1))
  unfold kMatrix
  rw [residual_affine,map_add,coeff_C_mul,sub_mul,one_mul,map_sub,PowerSeries.X_eq,monomial_mul_monomial,mul_one]
  simp only [coeff_monomial,Fin.ext_iff]
  rw [Nat.add_comm 1 (j:ℕ)]
  ring
theorem kMatrix_diag (n:ℕ) (i:Fin n):kMatrix n i i= -1:=by
  unfold kMatrix;have ne:i.val≠i.val+1:=by omega
  simp [ne]
theorem kMatrix_lower (n:ℕ): (kMatrix n).IsLowerTriangular:=by
  intro i j p
  have ne:i≠j:=ne_of_lt p
  have b:i.val≠j.val+1:=by have e:i.val<j.val:=p;omega
  simp [kMatrix,ne,b]
theorem kMatrix_det (n:ℕ):(kMatrix n).det=(-1:ℂ)^n:=by
  rw [Matrix.det_of_isLowerTriangular _ (kMatrix_lower n)]
  simp [kMatrix_diag,Finset.prod_const,Finset.card_univ]
def obstructionPolynomial (n:ℕ):Polynomial ℂ:=
  Matrix.det ((Polynomial.X:Polynomial ℂ)•(kMatrix n).map Polynomial.C+
      (hMatrix n 0).map Polynomial.C)
theorem obstruction_coeff (n:ℕ):(obstructionPolynomial n).coeff n=(-1:ℂ)^n:=by
  unfold obstructionPolynomial
  have H:=Polynomial.coeff_det_X_add_C_card (kMatrix n) (hMatrix n 0)
  simpa only [Fintype.card_fin,kMatrix_det] using H
theorem obstruction_degree (n:ℕ):(obstructionPolynomial n).natDegree=n:=by
  have U: (obstructionPolynomial n).natDegree≤n:=by
    unfold obstructionPolynomial
    simpa only [Fintype.card_fin] using Polynomial.natDegree_det_X_add_C_le (kMatrix n) (hMatrix n 0)
  have L:n≤(obstructionPolynomial n).natDegree:=Polynomial.le_natDegree_of_ne_zero (by rw [obstruction_coeff];exact pow_ne_zero _ (by norm_num))
  exact le_antisymm U L
theorem obstruction_eval (n:ℕ) (κ:ℂ): (obstructionPolynomial n).eval κ=(hMatrix n κ).det:=by
  unfold obstructionPolynomial
  change Polynomial.evalRingHom κ (Matrix.det _)=_
  rw [RingHom.map_det,hMatrix_affine n κ]
  congr 1
  ext i j
  simp [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;>ring
theorem every_level_has_obstruction {n:ℕ} (h:0<n):
    ∃κ:ℂ,(hMatrix n κ).det=0:=by
  have p:(obstructionPolynomial n).natDegree≠0:=by rw [obstruction_degree];exact h.ne'
  have pn:obstructionPolynomial n≠0:=by intro z;rw [z,Polynomial.natDegree_zero] at p;exact p rfl
  have d:(obstructionPolynomial n).degree≠0:=by rw [Polynomial.degree_eq_natDegree pn];simpa using p
  obtain ⟨κ,H⟩:=IsAlgClosed.exists_root _ d
  exact ⟨κ,by rw [←obstruction_eval];exact H⟩
#print axioms obstruction_degree
#print axioms obstruction_eval
#print axioms every_level_has_obstruction
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

