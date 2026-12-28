import AdS5CFT4.Perturbative.BetaCenterProjection

/-! # Each deleted central chiral line has an exact norm

The two internal insertions have equal central norm loss, not an
assumed suppression from counting boundaries. A rank-one matrix trace,
computed from the literal q-commutator acting on the identity, gives
|1-q|²/N times the external color norm.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BetaFinite
open Matrix
open AdjointBox (M K)
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
variable {N : ℕ}

theorem vec_hs2 (A : M N) : vec A ⬝ᵥ star (vec A)=hs2 A := by
  unfold vec hs2
  simp only [dotProduct,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Pi.star_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem center_loss (q : ℂ) (A : M N) :
    (Q q A*center N*(Q q A)ᴴ).trace =
      (1/(N:ℂ)) * ((1-q)*conj (1-q)) * hs2 A := by
  simp only [center,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,Matrix.vecMul_conjTranspose,star_d,Q_center_vec,
    Matrix.trace_smul,smul_eq_mul,Matrix.trace_vecMulVec]
  rw [show star ((1-q) • vec A) = conj (1-q) • star (vec A) by
    ext ij; simp [smul_eq_mul]]
  rw [smul_dotProduct,dotProduct_smul,vec_hs2]
  simp only [smul_eq_mul]
  ring

theorem center_loss_right (q : ℂ) (A : M N) :
    ((Q q A)ᴴ*center N*Q q A).trace =
      (1/(N:ℂ)) * ((1-q)*conj (1-q)) * hs2 A := by
  have H := center_loss (conj q) Aᴴ
  rw [← Q_dagger,Matrix.conjTranspose_conjTranspose] at H
  rw [H]
  have V : hs2 Aᴴ=hs2 A := by
    simp only [hs2,Matrix.conjTranspose_conjTranspose]
    exact Matrix.trace_mul_comm A Aᴴ
  rw [V]
  simp only [map_sub,map_one,Complex.conj_conj]
  ring

#print axioms center_loss
#print axioms center_loss_right
end AdS5CFT4.Perturbative.BetaFinite
