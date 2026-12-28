import AdS5CFT4.Perturbative.AdjointBoxColor
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Finite-color q-commutator norm before the SU(N) projection

The actual two chiral internal color lines of the cubic superpotential
are represented by the map Y ↦ A Y − q Y A. The second internal
contraction uses its ordinary trace pairing and complex conjugate.
Use the product-index map of the preceding adjoint-box calculation,
now with arbitrary complex q. The omitted central line is projected
in a separate leaf; it cannot simply be ignored at nonzero beta.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BetaFinite
open Matrix
open scoped Kronecker ComplexConjugate BigOperators
open AdjointBox (M K lr lr_mul lr_trace)
set_option linter.unusedSimpArgs false
variable {N : ℕ}

def Q (q : ℂ) (A : M N) : K N := lr A 1 - q • lr 1 A

theorem actual_Q (q : ℂ) (A X : M N) (i j : Fin N) :
    (Q q A).mulVec (fun ij => X ij.1 ij.2) (i,j) =
      (A*X-q •(X*A)) i j := by
  simp only [Matrix.mulVec,dotProduct,Q,lr,Matrix.transpose_one,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,Matrix.transpose_apply,
    sub_mul,Finset.sum_sub_distrib,Fintype.sum_prod_type,Matrix.mul_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    simp [Matrix.one_apply]
  · simp_rw [mul_assoc,←Finset.mul_sum]
    congr 1
    simp [Matrix.one_apply,mul_comm]

theorem lr_dagger (A B : M N) : (lr A B)ᴴ=lr Aᴴ Bᴴ := by
  simp only [lr,Matrix.conjTranspose_kronecker]
  rfl

theorem Q_dagger (q : ℂ) (A : M N) : (Q q A)ᴴ=Q (conj q) Aᴴ := by
  simp [Q,lr_dagger,Matrix.conjTranspose_smul]

def hs2 {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℂ := (Aᴴ*A).trace

theorem actual_ambient_color (q : ℂ) (A : M N) (hA : A.trace=0) :
    hs2 (Q q A) = (N:ℂ)*(1+conj q*q)*hs2 A := by
  have hAc : Aᴴ.trace=0 := by simp [Matrix.trace_conjTranspose,hA]
  rw [hs2,Q_dagger]
  simp only [Q,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,lr_mul,lr_trace,
    Matrix.mul_one,Matrix.one_mul,Matrix.trace_one,Fintype.card_fin,
    hA,hAc,mul_zero,zero_mul,sub_zero,zero_sub,sub_neg_eq_add]
  rw [Matrix.trace_mul_comm A Aᴴ]
  unfold hs2
  ring

#print axioms actual_Q
#print axioms actual_ambient_color
end AdS5CFT4.Perturbative.BetaFinite
