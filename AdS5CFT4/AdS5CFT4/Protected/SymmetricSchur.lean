import AdS5CFT4.Protected.ColorLoops
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Sym.Card

/-! # Single-row Schur, all charges and ranks
Construct the one-row character projection of the *full* matrix trace permutations.
The original probability integral reduces to the complete loop polynomial at 1.
Burnside's lemma counts symmetric color occupations and gives k!·multichoose N k =
the rising color factorial, without confusing matrix entries with eigenvalues. -/
noncomputable section
namespace AdS5CFT4.Protected.SymmetricRow
open MeasureTheory Finset MvPolynomial Filter
open scoped Classical ComplexConjugate
open ColorLoops
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace MatrixPoly)
open AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits (bag bag_surjective actual_Weyl_orbit_iff)
variable {N n : ℕ}

private local instance slotAction : MulAction (TraceType n) (Coloring N n) where
  smul p u := u ∘ p.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def orbitBag (N n : ℕ) :
    Quotient (MulAction.orbitRel (TraceType n) (Coloring N n)) ≃ Sym (Fin N) n := by
  let q : Quotient (MulAction.orbitRel (TraceType n) (Coloring N n)) → Sym (Fin N) n :=
    Quotient.lift bag (fun u v ⟨p,hp⟩ => (actual_Weyl_orbit_iff u v).mpr ⟨p.symm,hp.symm⟩)
  apply Equiv.ofBijective q
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ u =>
      induction y using Quotient.inductionOn with | _ v =>
        intro h
        obtain ⟨p,hp⟩ := (actual_Weyl_orbit_iff u v).mp h
        exact Quotient.sound ⟨p.symm,hp.symm⟩
  · intro w
    obtain ⟨u,hu⟩ := bag_surjective w
    exact ⟨Quotient.mk _ u,hu⟩

private theorem fixed_count (N : ℕ) (p : TraceType n) :
    Fintype.card (MulAction.fixedBy (Coloring N n) p) = N^(cycles p) := by
  rw [← coloring_count]
  let e : MulAction.fixedBy (Coloring N n) p ≃ {u : Coloring N n // consistent p u} :=
    Equiv.subtypeEquivRight (fun u => by
      change (u ∘ p.symm = u) ↔ ∀ i, u (p i) = u i
      constructor
      · intro h i
        simpa using (congrFun h (p i)).symm
      · intro h
        funext i
        simpa using (h (p.symm i)).symm)
  rw [Fintype.card_congr e]
  simp [Fintype.card_subtype]

theorem sum_mesh (N n : ℕ) :
    (∑ p : TraceType n, N^(cycles p)) = n.factorial * Nat.multichoose N n := by
  let h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (TraceType n) (Coloring N n)
  rw [Fintype.card_congr (orbitBag N n)] at h
  simpa only [fixed_count, Sym.card_sym_eq_multichoose, Fintype.card_fin,
    Fintype.card_perm, mul_comm] using h

/-- S_k character projection for the trivial representation, normalized by k!. -/
def row (N n : ℕ) : MatrixPoly N :=
  ((n.factorial:ℂ)⁻¹) • ∑ s : TraceType n, literalTrace s

/-- Sesquilinearity of the actual integral for finite linear combinations over the full
matrix entry space; an arbitrary operator can have repeated matrix labels. -/
theorem trace_superposition (N n m : ℕ) (a : TraceType n → ℂ) (b : TraceType m → ℂ) :
    Gaussian.inner (∑ s, a s • literalTrace (N:=N) s) (∑ t, b t • literalTrace (N:=N) t) =
      ∑ s, ∑ t, (conj (a s)*b t)*Gaussian.inner (literalTrace (N:=N) s) (literalTrace t) := by
  have h (s : TraceType n) (t : TraceType m) (X : (Fin N × Fin N) → ℂ) :
      conj (a s * eval X (literalTrace s)) * (b t * eval X (literalTrace t)) =
       (conj (a s)*b t)*(conj (eval X (literalTrace s)) * eval X (literalTrace t)) := by
    rw [map_mul]; ring
  simp_rw [Gaussian.inner, map_sum, smul_eq_C_mul, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
  simp_rw [←map_mul, h]
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ =>
    (Gaussian.integrable_pair (literalTrace s) (literalTrace t)).const_mul _))]
  simp_rw [integral_finsetSum _ (fun t _ => (Gaussian.integrable_pair _ (literalTrace t)).const_mul _),
    integral_const_mul]

private def ranging (s p : TraceType n) : TraceType n ≃ TraceType n :=
  ((Equiv.mulLeft p⁻¹).trans (Equiv.mulRight p)).trans (Equiv.mulRight s⁻¹)

private theorem sum_all (N n : ℕ) (s : TraceType n) :
    ∑ t : TraceType n, ∑ p : TraceType n, (N:ℂ)^(cycles (loopPerm s t p)) =
        (n.factorial:ℂ) * (n.factorial * Nat.multichoose N n:ℕ) := by
  rw [Finset.sum_comm]
  have h (p : TraceType n) :
      ∑ t : TraceType n, (N:ℂ)^(cycles (loopPerm s t p)) =
      (n.factorial * Nat.multichoose N n:ℕ) := by
    have he := Equiv.sum_comp (ranging s p) (fun t : TraceType n => (N:ℂ)^cycles t)
    change (∑ t : TraceType n,(N:ℂ)^cycles (loopPerm s t p)) = _ at he
    rw [he]
    exact_mod_cast sum_mesh N n
  simp [h, Fintype.card_perm]

theorem row_norm (N n : ℕ) :
    Gaussian.inner (row N n) (row N n) = (n.factorial * Nat.multichoose N n:ℕ) := by
  have h : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold row
  simp_rw [Finset.smul_sum]
  rw [trace_superposition]
  simp_rw [actual_loop_gram, ← Finset.mul_sum, sum_all]
  simp [Fintype.card_perm]
  field_simp

end AdS5CFT4.Protected.SymmetricRow
#print axioms AdS5CFT4.Protected.SymmetricRow.sum_mesh
#print axioms AdS5CFT4.Protected.SymmetricRow.row_norm
