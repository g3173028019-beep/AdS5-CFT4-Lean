import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
/-! Finite Hilbert-Schmidt matrices and left multiplication.
Orthogonal projection onto a multiplicative, adjoint-stable
matrix subspace commutes with every left action from it. -/
noncomputable section
namespace AdS5CFT4.SUSY.FiniteMatrixProjection
open Matrix Finset Submodule
open scoped Classical BigOperators Matrix

abbrev Mat (ι:Type*) := Matrix ι ι ℂ
abbrev HMat (ι:Type*) := EuclideanSpace ℂ (ι×ι)

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def pack : Mat ι≃ₗ[ℂ]HMat ι where
  toFun A:=WithLp.toLp 2 (fun p=>A p.1 p.2)
  invFun v:=Matrix.of (fun i j=>v (i,j))
  left_inv A:=by ext i j;rfl
  right_inv v:=by ext p;rfl
  map_add' A B:=by ext p;rfl
  map_smul' z A:=by ext p;rfl

lemma pack_apply (A:Mat ι) (i j:ι) : pack A (i,j)=A i j := rfl

lemma unpack_apply (v:HMat ι) (i j:ι) : pack.symm v i j=v (i,j) := rfl

lemma inner_pack (A B:Mat ι) : inner ℂ (pack A) (pack B)=Matrix.trace (Aᴴ*B) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change B j i*star (A j i)=star (A j i)*B j i
  exact mul_comm _ _

def leftOp (A:Mat ι) : HMat ι→ₗ[ℂ]HMat ι where
  toFun v:=pack (A*pack.symm v)
  map_add' v w:=by rw [map_add,Matrix.mul_add,map_add]
  map_smul' z v:=by rw [map_smul,Matrix.mul_smul,map_smul];rfl

lemma left_pack (A B:Mat ι) : leftOp A (pack B)=pack (A*B) := by simp [leftOp]

theorem left_adjoint (A:Mat ι) (u v:HMat ι) :
    inner ℂ (leftOp A u) v=inner ℂ u (leftOp Aᴴ v) := by
  obtain ⟨U,rfl⟩:=pack.surjective u
  obtain ⟨V,rfl⟩:=pack.surjective v
  simp only [left_pack,inner_pack,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def space (P:Submodule ℂ (Mat ι)) : Submodule ℂ (HMat ι) := P.map pack.toLinearMap

lemma pack_mem (P:Submodule ℂ (Mat ι)) (A:Mat ι) : pack A∈space P ↔ A∈P := by
  constructor
  · rintro ⟨B,hB,E⟩
    exact (pack.injective E) ▸ hB
  · intro H;exact ⟨A,H,rfl⟩

lemma left_space (P:Submodule ℂ (Mat ι)) (mulP:∀A∈P,∀B∈P,A*B∈P)
    {A:Mat ι} (hA:A∈P) {v:HMat ι} (hv:v∈space P) :
    leftOp A v∈space P := by
  obtain ⟨B,hB,rfl⟩:=hv
  change leftOp A (pack B)∈space P
  rw [left_pack,pack_mem]
  exact mulP A hA B hB

lemma left_ortho (P:Submodule ℂ (Mat ι)) (mulP:∀A∈P,∀B∈P,A*B∈P)
    {A:Mat ι} (hA:Aᴴ∈P) {v:HMat ι} (hv:v∈(space P)ᗮ) :
    leftOp A v∈(space P)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  have J:=left_adjoint Aᴴ w v
  rw [Matrix.conjTranspose_conjTranspose] at J
  rw [←J]
  exact (Submodule.mem_orthogonal _ _).mp hv _ (left_space P mulP hA hw)

def projector (P:Submodule ℂ (Mat ι)) : HMat ι→ₗ[ℂ]HMat ι := (space P).starProjection.toLinearMap

theorem projection_commutes_left (P:Submodule ℂ (Mat ι))
    (mulP:∀A∈P,∀B∈P,A*B∈P) (starP:∀A∈P,Aᴴ∈P) (A:Mat ι) (hA:A∈P)
    (v:HMat ι) : projector P (leftOp A v)=leftOp A (projector P v) := by
  have H:=left_ortho P mulP (starP A hA) ((space P).sub_starProjection_mem_orthogonal v)
  have M:=left_space P mulP hA ((space P).starProjection_apply_mem v)
  change (space P).starProjection (leftOp A v)=leftOp A ((space P).starProjection v)
  apply (space P).eq_starProjection_of_mem_orthogonal M
  rw [←map_sub]
  exact H

#print axioms left_adjoint
#print axioms projection_commutes_left
end AdS5CFT4.SUSY.FiniteMatrixProjection
