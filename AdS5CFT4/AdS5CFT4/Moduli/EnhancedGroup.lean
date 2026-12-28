import AdS5CFT4.Moduli.KernelSlice
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.Group.Subgroup.Ker

/-! The full unbroken compact U(N) group at a collision. Rather than
count dimensions, exhibit a faithful homomorphism from the product of
unitary groups on the joint multiplicity spaces, and prove its image is
exactly the physical matrix stabilizer. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix
open scoped Matrix

section FiberBlocks
variable {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
variable (e : (Σ k, ι k) ≃ Fin N)

def packColor (B : ∀ k, Matrix (ι k) (ι k) ℂ) : Color N :=
  Matrix.reindex e e (Matrix.blockDiagonal' B)

theorem packColor_one : packColor ι e (fun _ ↦ 1) = 1 := by
  change Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal' (1 : ∀ k, Matrix (ι k) (ι k) ℂ)) = 1
  rw [Matrix.blockDiagonal'_one, map_one]

theorem packColor_mul (A B : ∀ k, Matrix (ι k) (ι k) ℂ) :
    packColor ι e (fun k ↦ A k * B k) = packColor ι e A * packColor ι e B := by
  change Matrix.reindexAlgEquiv ℂ ℂ e _ = Matrix.reindexAlgEquiv ℂ ℂ e _ * Matrix.reindexAlgEquiv ℂ ℂ e _
  rw [Matrix.blockDiagonal'_mul, map_mul]

theorem packColor_star (B : ∀ k, Matrix (ι k) (ι k) ℂ) :
    packColor ι e (fun k ↦ star (B k)) = star (packColor ι e B) := by
  change Matrix.reindexStarAlgEquiv ℂ ℂ e (Matrix.blockDiagonal' (fun k ↦ (B k)ᴴ)) =
    star (Matrix.reindexStarAlgEquiv ℂ ℂ e _)
  rw [← Matrix.blockDiagonal'_conjTranspose]
  exact map_star _ _

theorem packColor_injective : Function.Injective (packColor ι e) :=
  (Matrix.reindex e e).injective.comp Matrix.blockDiagonal'_injective

theorem packColor_unitary_iff (B : ∀ k, Matrix (ι k) (ι k) ℂ) :
    packColor ι e B ∈ Matrix.unitaryGroup (Fin N) ℂ ↔
    ∀ k, B k ∈ Matrix.unitaryGroup (ι k) ℂ := by
  simp only [Matrix.mem_unitaryGroup_iff', ← packColor_star, ← packColor_mul,
    ← packColor_one (ι := ι) (e := e)]
  exact (packColor_injective ι e).eq_iff.trans funext_iff

def unbrokenBlockMap : (∀ k, Matrix.unitaryGroup (ι k) ℂ) →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun U := ⟨packColor ι e (fun k ↦ (U k).val),
    (packColor_unitary_iff ι e _).mpr fun k ↦ (U k).prop⟩
  map_one' := Subtype.ext (packColor_one ι e)
  map_mul' U V := Subtype.ext (packColor_mul ι e (fun k ↦ (U k).val) fun k ↦ (V k).val)

theorem unbrokenBlockMap_injective : Function.Injective (unbrokenBlockMap ι e) := by
  intro U V h
  have hu := (packColor_injective ι e) (congrArg Subtype.val h)
  funext k
  exact Subtype.ext (congrFun hu k)

/-- Exact multiplicative product decomposition onto the image subgroup.
The next lemma identifies it by the original scalar fields, not by definition. -/
def unbrokenProduct : (∀ k, Matrix.unitaryGroup (ι k) ℂ) ≃* (unbrokenBlockMap ι e).range :=
  MonoidHom.ofInjective (unbrokenBlockMap_injective ι e)

theorem unbroken_range_iff (x : Positions N) (v : κ → RealSix) (hv : Function.Injective v)
    (sites : ∀ (k : κ) (i : ι k), x (e ⟨k,i⟩) = v k) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    U ∈ (unbrokenBlockMap ι e).range ↔ ∀ I, Commute (diagonalScalars x I) U.val := by
  rw [diagonal_centralizer_iff]
  constructor
  · rintro ⟨G,rfl⟩ a b h
    obtain ⟨⟨k,i⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨l,j⟩,rfl⟩ := e.surjective b
    have hkl : k ≠ l := fun hk ↦ h ((sites k i).trans ((congrArg v hk).trans (sites l j).symm))
    change (Matrix.blockDiagonal' fun k ↦ (G k).val) (e.symm (e ⟨k,i⟩)) (e.symm (e ⟨l,j⟩)) = _
    simpa only [Equiv.symm_apply_apply] using Matrix.blockDiagonal'_apply_ne (fun k ↦ (G k).val) i j hkl
  · intro h
    let B : ∀ k, Matrix (ι k) (ι k) ℂ := fun k ↦ Matrix.of fun i j ↦ U.val (e ⟨k,i⟩) (e ⟨k,j⟩)
    have recovers : packColor ι e B = U.val := by
      ext a b
      obtain ⟨⟨k,i⟩,rfl⟩ := e.surjective a
      obtain ⟨⟨l,j⟩,rfl⟩ := e.surjective b
      change Matrix.blockDiagonal' B (e.symm (e ⟨k,i⟩)) (e.symm (e ⟨l,j⟩)) = _
      simp only [Equiv.symm_apply_apply]
      by_cases eq : k = l
      · subst l
        exact Matrix.blockDiagonal'_apply_eq B k i j
      · rw [Matrix.blockDiagonal'_apply_ne B i j eq]
        exact (h _ _ fun ee ↦ eq (hv ((sites k i).symm.trans (ee.trans (sites l j))))).symm
    have hB := (packColor_unitary_iff ι e B).mp (recovers ▸ U.prop)
    exact ⟨fun k ↦ ⟨B k,hB k⟩,Subtype.ext recovers⟩

end FiberBlocks

/-- Specialize the preceding block model to the **actual** finite set of
distinct six-vector eigenvalues, including any pattern of multiplicities. -/
theorem actual_unbroken_product {N : ℕ} (x : Positions N) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (v : κ → RealSix)
      (ι : κ → Type) (_ : ∀ k, Fintype (ι k)) (_ : ∀ k, DecidableEq (ι k))
      (e : (Σ k, ι k) ≃ Fin N), Function.Injective v ∧
      (∀ k i, x (e ⟨k,i⟩) = v k) ∧
      (∀ U : Matrix.unitaryGroup (Fin N) ℂ, U ∈ (unbrokenBlockMap ι e).range ↔
        ∀ I, Commute (diagonalScalars x I) U.val) := by
  classical
  let κ := Set.range x
  let lab : Fin N → κ := fun a ↦ ⟨x a,⟨a,rfl⟩⟩
  let K (k : κ) := {a : Fin N // lab a = k}
  let e : (Σ k, K k) ≃ Fin N := Equiv.sigmaFiberEquiv lab
  have hs (k : κ) (i : K k) : x (e ⟨k,i⟩) = k.val := congrArg Subtype.val i.prop
  refine ⟨κ,inferInstance,inferInstance,Subtype.val,K,fun _ ↦ inferInstance,
    fun _ ↦ inferInstance,e,Subtype.coe_injective,hs,?_⟩
  exact unbroken_range_iff _ _ _ _ Subtype.coe_injective hs

#print axioms unbrokenProduct
#print axioms actual_unbroken_product
end AdS5CFT4.Moduli
