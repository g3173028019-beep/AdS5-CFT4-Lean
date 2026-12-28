import AdS5CFT4.Moduli.CoulombFermionRoot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! The actual Wick-rotated root operator has sixteen equal positive
squared singular values of the chiral symbol at arbitrary real momentum.
The original Lorentzian Yukawa root supplies its six internal entries.
Euclidean complexification is not Lorentzian MW reality; a Gaussian
measure and Pfaffian contour are subsequent physical inputs. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion
open Gauge Matrix Complex Finset SUSY SUSY.IIBSpin SUSY.IIBSpin.EuInstanton
open scoped BigOperators Kronecker

theorem small_gamma_dagger(j:Fin 5):(SchurKK.Γ j)ᴴ=SchurKK.Γ j:=by
  fin_cases j <;> apply Matrix.ext <;>intro a b <;>rcases a with a|a <;>
    rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
    norm_num [SchurKK.Γ,SchurKK.radial,SchurKK.off,SchurKK.fourth,
      SchurKK.sig,pauli,Matrix.conjTranspose_apply,Matrix.one_apply]

theorem tau_dagger(j:Fin 5):(τ j)ᴴ=τ j:=by
  refine Fin.lastCases ?_ (fun i=>?_) j
  · rw [τ_last,Matrix.conjTranspose_neg,small_gamma_dagger]
  · rw [τ_cast,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,small_gamma_dagger,
      small_gamma_dagger,SchurKK.gamma_anti (Fin.succ_ne_zero _)]
    simp

theorem aK_dagger(A:M):(aK A)ᴴ=aK Aᴴ:=by
  simp [aK,Matrix.conjTranspose_kronecker]

theorem sK_dagger(A:M):(sK A)ᴴ=sK Aᴴ:=by
  simp [sK,Matrix.conjTranspose_kronecker]

theorem actual_Egamma_dagger(i:I10):(EΓ i)ᴴ=EΓ i:=by
  cases i with
  | inl i=>
    have E:EΓ (.inl i)=oddA (SchurKK.Γ i):=by
      by_cases h:i=0
      · subst i
        simp only [EΓ,if_pos rfl,g10,Sum.elim_inl,GA,ga,scaleA,oddA,aK_smul,
          Matrix.fromBlocks_smul,smul_zero,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
        norm_num [Complex.I_mul_I]
      · simp [EΓ,g10,GA,ga,scaleA,h]
    rw [E]
    simp [oddA,Matrix.fromBlocks_conjTranspose,aK_dagger,small_gamma_dagger]
  | inr i=>
    simp [EΓ,g10,GS,oddS,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_smul,
      sK_dagger,tau_dagger]

theorem actual_slash_dagger(q:I10→ℝ):(slash q)ᴴ=slash q:=by
  unfold slash
  simp [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,actual_Egamma_dagger]

theorem actual_Egamma_diagonal_zero(i:I10)(a b:S16):
    EΓ i (.inl a) (.inl b)=0 ∧ EΓ i (.inr a) (.inr b)=0:=by
  cases i <;> simp [EΓ,g10,GA,GS,oddA,oddS]

theorem actual_slash_diagonal_zero(q:I10→ℝ)(a b:S16):
    slash q (.inl a) (.inl b)=0 ∧ slash q (.inr a) (.inr b)=0:=by
  constructor <;> simp [slash,actual_Egamma_diagonal_zero]

def Dplus(q:I10→ℝ):M16:=(slash q).submatrix Sum.inr Sum.inl

theorem actual_chiral_slash(q:I10→ℝ):
    slash q=fromBlocks 0 (Dplus q)ᴴ (Dplus q) 0:=by
  apply Matrix.ext;intro a b
  rcases a with a|a <;> rcases b with b|b
  · exact (actual_slash_diagonal_zero q a b).1
  · have H:=congrArg (fun A:M32=>A (.inl a) (.inr b)) (actual_slash_dagger q)
    exact H.symm
  · rfl
  · exact (actual_slash_diagonal_zero q a b).2

theorem actual_chiral_singular_square(q:I10→ℝ):
    (Dplus q)ᴴ*Dplus q=(euNorm q:ℂ) • (1:M16):=by
  have H:=slash_square q
  rw [actual_chiral_slash,Matrix.fromBlocks_multiply] at H
  apply Matrix.ext;intro a b
  have E:=congrArg (fun A:M32=>A (.inl a) (.inl b)) H
  simpa [Matrix.one_apply] using E

def Eenergy(p:Space→ℝ)(d:ScalarLabel→ℝ):ℝ:=(∑μ,p μ^2)+massSq d

theorem euclidean_root_norm(p:Space→ℝ)(d:ScalarLabel→ℝ):
    euNorm (tenCoeff p d)=Eenergy p d:=by
  unfold euNorm tenCoeff Eenergy massSq
  rw [Equiv.sum_comp SUSY.ClassicalSYM.labelEquiv (fun l:Label=>((Sum.elim p (fun I=> -d I) l):ℝ)^2)]
  simp [Fintype.sum_sum_type]

theorem actual_W_chiral_square(p:Space→ℝ)(d:ScalarLabel→ℝ):
    (Dplus (tenCoeff p d))ᴴ*Dplus (tenCoeff p d)=(Eenergy p d:ℂ) • (1:M16):=by
  rw [actual_chiral_singular_square,euclidean_root_norm]

theorem actual_W_chiral_det(p:Space→ℝ)(d:ScalarLabel→ℝ):
    ((Dplus (tenCoeff p d))ᴴ*Dplus (tenCoeff p d)).det=(Eenergy p d:ℂ)^16:=by
  rw [actual_W_chiral_square,Matrix.det_smul,Matrix.det_one,mul_one]
  congr 1

#print axioms actual_Egamma_dagger
#print axioms actual_W_chiral_square
#print axioms actual_W_chiral_det
end AdS5CFT4.Moduli.CoulombFermion
