import AdS5CFT4.Protected.KKScalarMixing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.Complex.Basic

/-! # Count the KK angular polarizations, not color trace partitions
Use six commuting auxiliary SO(6)-vector labels x_i. A covariant symmetric
rank-k polarization pairs with degree-k monomials. Tracelessness is the *actual*
linear condition T((Σ_i x_i²)q)=0, i.e. contracting two tensor indices
with the Euclidean metric, for every remaining monomial. Multiplication by
Σ_i x_i² is injective in the polynomial ring, so the exact dimension follows
by rank-nullity, not by fitting a few representations. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Polarization
open MvPolynomial Finset
open scoped Classical
abbrev Axis := Fin 6
abbrev P := MvPolynomial Axis ℂ
abbrev Shell (k : ℕ) := homogeneousSubmodule Axis ℂ k

theorem shell_rank (k : ℕ) : Module.finrank ℂ (Shell k) = (k+5).choose 5 := by
  let S := {d : Axis →₀ ℕ | d.degree = k}
  let b : Sym Axis k ≃ S := Sym.equivNatSum Axis k
  letI : Fintype S := Fintype.ofEquiv (Sym Axis k) b
  unfold Shell
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (restrictSupport ℂ S) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℂ S), ← Fintype.card_congr b,
      Sym.card_sym_eq_choose, Fintype.card_fin, show 6+k-1=k+5 by omega]
  simpa using (Nat.choose_symm (n:=k+5) (k:=k) (by omega)).symm

def radiusSq : P := ∑ i, X i ^ 2
theorem radiusSq_ne : radiusSq ≠ 0 := by
  intro h
  have z := congrArg (eval (fun i : Axis => if i = 0 then (1:ℂ) else 0)) h
  simpa [radiusSq] using z
theorem radiusSq_hom : radiusSq.IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X ℂ i).pow 2

/-- Insertion of the actual Euclidean metric in a symmetric tensor. -/
def metricInsert (k : ℕ) : Shell k →ₗ[ℂ] Shell (k+2) where
  toFun q := ⟨(q:P)*radiusSq,q.property.mul radiusSq_hom⟩
  map_add' a b := Subtype.ext (add_mul _ _ _)
  map_smul' c a := Subtype.ext (smul_mul_assoc _ _ _)

theorem metricInsert_inj (k : ℕ) : Function.Injective (metricInsert k) := by
  intro p q h
  apply Subtype.ext
  exact mul_right_cancel₀ radiusSq_ne (congrArg Subtype.val h)

def tracelessTensors (k : ℕ) : Submodule ℂ (Module.Dual ℂ (Shell (k+2))) :=
  (LinearMap.range (metricInsert k)).dualAnnihilator

theorem traceless_tensor_iff (k : ℕ) (t : Module.Dual ℂ (Shell (k+2))) :
    t ∈ tracelessTensors k ↔ ∀ q : Shell k, t (metricInsert k q) = 0 := by
  rw [tracelessTensors, Submodule.mem_dualAnnihilator]
  constructor
  · intro h q
    exact h _ ⟨q,rfl⟩
  · rintro h _ ⟨q,rfl⟩
    exact h q

/-- A degree-J spherical harmonic polarization with J=k+2: its exact finite dimension
is dim Sym^J ℂ⁶ − dim Sym^(J−2) ℂ⁶. This is a different count from the number of
independent finite-rank SYM *color* multi-traces of the same charge. -/
theorem tensor_rank_add (k : ℕ) :
    Module.finrank ℂ (tracelessTensors k) + (k+5).choose 5 = (k+7).choose 5 := by
  letI : Module.Finite ℂ (Shell (k+2)) := Module.finite_of_finrank_pos (by rw [shell_rank]; exact Nat.choose_pos (by omega))
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (metricInsert k))
  rw [← (LinearEquiv.ofInjective (metricInsert k) (metricInsert_inj k)).finrank_eq,shell_rank,shell_rank] at h
  change Module.finrank ℂ (LinearMap.range (metricInsert k)).dualAnnihilator + _ = _
  rw [Nat.add_comm]
  convert h using 1

private theorem choose5 (k : ℕ) : ((k+5).choose 5 : ℚ) =
    ((k:ℚ)+1)*(k+2)*(k+3)*(k+4)*(k+5)/120 := by
  have h := (Nat.ascFactorial_eq_factorial_mul_choose k 5)
  have e := congrArg (fun n : ℕ => (n:ℚ)) h
  norm_num [Nat.ascFactorial_succ,Nat.factorial] at e
  push_cast at e
  linarith

/-- Closed multiplicity for the [0,J,0] family, J=k+2:
12 dim = (J+1)(J+2)^2(J+3). -/
theorem SO6_multiplicity (k : ℕ) :
    12*(Module.finrank ℂ (tracelessTensors k):ℚ) =
      ((k:ℚ)+3)*(k+4)^2*(k+5) := by
  have h := congrArg (fun q : ℕ => (q:ℚ)) (tensor_rank_add k)
  push_cast at h
  rw [show k+7=k+2+5 by omega,choose5,choose5] at h
  push_cast at h
  linear_combination 12*h

end AdS5CFT4.Protected.KK.Polarization
#print axioms AdS5CFT4.Protected.KK.Polarization.traceless_tensor_iff
#print axioms AdS5CFT4.Protected.KK.Polarization.SO6_multiplicity
