import AdS5CFT4.Localization.BPSTWeylSpin
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! # Actual top exterior coefficient for the sixteen exact zero modes
Four SU(4) flavors, each with two conformal and two Poincaré zero modes.
External spin polarizations are 1,2,1,2 in each flavor, with independent
separated positions. Row subtraction removes the center and column
rescaling removes the size. Vanishing/nonvanishing is not stipulated. -/
open Matrix Complex
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.BPSTBerezin
open BPSTConnection BPSTWeylSpin
abbrev B:=Fin 2 ⊕ Fin 2
abbrev Fam:=B × Fin 4
def top {ι : Type*} [Fintype ι] [DecidableEq ι] (A:Matrix ι ι ℂ) : ℂ :=
  let e:=Fintype.equivFin ι
  exteriorPower.pairingDual ℂ (Fin (Fintype.card ι)→ℂ) (Fintype.card ι)
    (exteriorPower.ιMulti _ _ (fun j : Fin (Fintype.card ι) ↦LinearMap.proj j))
    (exteriorPower.ιMulti _ _ (fun i ↦(Matrix.reindex e e A) i))
theorem exterior_top {ι : Type*} [Fintype ι] [DecidableEq ι] (A:Matrix ι ι ℂ) : top A=A.det := by
  unfold top;rw [exteriorPower.pairingDual_ιMulti_ιMulti]
  exact Matrix.det_reindex_self _ _
def rows (a:X) (x:Fin 2→X) : M := fun i j ↦slash (x i-a) i j
private theorem slash_sub (u v : X) : slash (u-v)=slash u-slash v := by
  unfold slash;simp only [Pi.sub_apply,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib]
def separated (x y : Fin 2→X) : M := fun i j ↦slash (y i-x i) i j
theorem translation (a:X) (x y:Fin 2→X) : rows a y-rows a x=separated x y := by
  ext i j;change slash (y i-a) i j-slash (x i-a) i j=slash (y i-x i) i j
  simp_rw [slash_sub,Matrix.sub_apply];ring
def four (s:ℂ) (P Q:M) : Matrix B B ℂ := Matrix.fromBlocks (s • (1:M)) (s⁻¹ • P) (s • (1:M)) (s⁻¹ • Q)
theorem four_det {s:ℂ} (h:s≠0) (P Q:M) : (four s P Q).det=(Q-P).det := by
  have E : four s P Q = Matrix.fromBlocks (1:M) P (1:M) Q *
      Matrix.fromBlocks (s • (1:M)) (0:M) (0:M) (s⁻¹ • (1:M)) := by
    rw [Matrix.fromBlocks_multiply];simp [four,Matrix.mul_smul]
  rw [E,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_one₁₁,Matrix.one_mul,
    Matrix.det_smul,Matrix.det_smul];simp [h]
def lower (x:Fam→X) (A:Fin 4) (i:Fin 2) := x (.inl i,A)
def upper (x:Fam→X) (A:Fin 4) (i:Fin 2) := x (.inr i,A)
def factors (r:ℝ) (a:X) (x:Fam→X) (A:Fin 4) := four (Real.sqrt r:ℂ) (rows a (lower x A)) (rows a (upper x A))
def insert (r:ℝ) (a:X) (x:Fam→X) (w:Fam→ℂ) :=
  top (Matrix.diagonal w * Matrix.blockDiagonal (factors r a x))
theorem sixteen {r:ℝ} (h:0<r) (a:X) (x:Fam→X) (w:Fam→ℂ) :
    insert r a x w=(∏j,w j)*∏A:Fin 4,(separated (lower x A) (upper x A)).det := by
  rw [insert,exterior_top,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_blockDiagonal]
  simp only [factors,four_det (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'),translation]
theorem genuine_nonzero_shape {r:ℝ} (h:0<r) (a:X) (x:Fam→X) (v:Fin 4→X)
    (E:∀ A i,upper x A i-lower x A i=v A) (w:Fam→ℂ) :
    insert r a x w=(∏j,w j)*∏A:Fin 4,((n2 (v A):ℝ):ℂ) := by
  rw [sixteen h]
  have C (A:Fin 4) : separated (lower x A) (upper x A)=slash (v A) := by ext i j;unfold separated;rw [E]
  simp_rw [C,BPSTWeylSpin.det]
#print axioms exterior_top
#print axioms sixteen
end AdS5CFT4.Localization.BPSTBerezin
