import AdS5CFT4.SUSY.CrossBispinor
import AdS5CFT4.SUSY.BlockOPELimit

/-! # Individual 4d conformal blocks on four-point spacetime configurations
The unordered roots of the physical two by two matrix are actual eigenvalues.
Every symmetric block, including its removable diagonal extension, therefore
defines a root-choice-independent function of four points invariant under
the actual SU(2,2) action wherever all four points stay in the affine chart.
Quantum spectral data and multiplying external weights are distinct inputs. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossRatios
open AdS5CFT4.SUSY.Conformal
open AdS5CFT4.SUSY.Super
open AdS5CFT4.SUSY.Blocks
open scoped Matrix Classical

theorem actual_eigenvalues {q:Quad} (b:interval (q 1) (q 3)≠0) (c:interval (q 0) (q 2)≠0)
    {z w:ℂ} (r:roots (U q:ℂ) (V q:ℂ) z w) (t:ℂ) :
    (∃s:Weyl,s≠0 ∧ spacetimeMatrix q *ᵥ s=t • s) ↔ t=z ∨ t=w := by
  have E : (∃s:Weyl,s≠0 ∧ spacetimeMatrix q *ᵥ s=t • s) ↔
      ∃s:Weyl,s≠0 ∧ (t • (1:Bispinor)-spacetimeMatrix q) *ᵥ s=0 := by
    simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero,eq_comm]
  rw [E,Matrix.exists_mulVec_eq_zero_iff,char_factors q b c r]
  simp [sub_eq_zero]

def symmetricReadout (F:ℂ→ℂ→ℂ) (u v:ℂ) : ℂ :=
  let z:=Classical.choose (roots_exist u v)
  let w:=Classical.choose (Classical.choose_spec (roots_exist u v))
  F z w

theorem readout_at {F:ℂ→ℂ→ℂ} (sym:∀z w,F z w=F w z) {u v z w:ℂ} (r:roots u v z w) :
    symmetricReadout F u v=F z w := by
  have s:=Classical.choose_spec (Classical.choose_spec (roots_exist u v))
  rcases unordered r s with h|h
  · exact congrArg₂ F h.1 h.2
  · exact (congrArg₂ F h.1 h.2).trans (sym _ _)

def fourPoint (a b Δ : ℂ) (ℓ:ℕ) (q:Quad) :=
  symmetricReadout (diagonalBlock (seed a b (high Δ ℓ)) (seed a b (low Δ ℓ))) (U q) (V q)

theorem fourPoint_at {q:Quad} {z w:ℂ} (r:roots (U q:ℂ) (V q:ℂ) z w) (a b Δ:ℂ) (ℓ:ℕ) :
    fourPoint a b Δ ℓ q=diagonalBlock (seed a b (high Δ ℓ)) (seed a b (low Δ ℓ)) z w :=
  readout_at (fun z w ↦ diagonal_symmetry _ _ z w) r

theorem fourPoint_off {q:Quad} {z w:ℂ} (r:roots (U q:ℂ) (V q:ℂ) z w) (ne:z≠w) (a b Δ:ℂ) (ℓ:ℕ) :
    fourPoint a b Δ ℓ q=dolanOsborn a b Δ ℓ z w := (fourPoint_at r a b Δ ℓ).trans (diagonal_off _ _ ne)

theorem fourPoint_invariant {G:TMat} (hu:pseudoUnitary G) (hd:G.det=1) (q:Quad)
    (hq : ∀i,(lower G (sigma (q i))).det≠0) (a b Δ:ℂ) (ℓ:ℕ) :
    fourPoint a b Δ ℓ (minkowskiMap G ∘ q)=fourPoint a b Δ ℓ q := by
  obtain ⟨u,v⟩:=both_invariant hu hd q hq
  unfold fourPoint; rw [u,v]

#print axioms actual_eigenvalues
#print axioms fourPoint_off
#print axioms fourPoint_invariant
end AdS5CFT4.SUSY.CrossRatios
