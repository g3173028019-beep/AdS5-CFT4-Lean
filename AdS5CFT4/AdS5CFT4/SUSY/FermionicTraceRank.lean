import AdS5CFT4.SUSY.ExteriorNewtonNilpotent
import AdS5CFT4.Protected.FermionAdjointTraceRing
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
/-! Genuine finite-color truncation of the single-adjoint odd matrix
word algebra (Amitsur--Levitzki exterior-matrix mechanism).
The entries of Psi² commute in the *actual* exterior CAR algebra.
The trace of every positive power of Psi² vanishes by its actual
graded-cyclic sign. Jacobi and Cayley-Hamilton apply in the generated
commutative subalgebra, not the ambient noncommutative Fock algebra. -/
noncomputable section
namespace AdS5CFT4.SUSY.FermionicTraceRank
open AdS5CFT4.Protected.FermionTrace Matrix
open scoped Classical IsMulCommutative

def evenAlg (N : ℕ) : Subalgebra ℂ (Fock N) :=
  Algebra.adjoin ℂ (Set.range (fun p : Color N => (mat N^2) p.1 p.2))

instance evenComm (N : ℕ) : IsMulCommutative (evenAlg N) := by
  unfold evenAlg
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ _
  show (mat N^2) p.1 p.2 * (mat N^2) q.1 q.2 = _
  have H := graded_power_entries N 2 2 p.1 p.2 q.1 q.2
  norm_num at H
  exact H

def evenMat (N : ℕ) : Matrix (Fin N) (Fin N) (evenAlg N) :=
  fun i j => ⟨(mat N^2) i j, Algebra.subset_adjoin ⟨(i,j),rfl⟩⟩

lemma actual_map (N : ℕ) :
  (evenMat N).map (evenAlg N).val.toRingHom = mat N^2 := rfl

lemma actual_trace_power (N : ℕ) (k : ℕ) (hk : 0<k) : trace ((evenMat N)^k) = 0 := by
  apply Subtype.ext
  change (evenAlg N).val.toRingHom (trace ((evenMat N)^k)) = 0
  rw [AddMonoidHom.map_trace, Matrix.map_pow, actual_map, ← pow_mul]
  have E : 2*k = 2*((k-1)+1) := by omega
  rw [E]
  exact all_even_traces N (k-1)

theorem actual_odd_matrix_nilpotence (N : ℕ) :
  mat N^(2*N)=0 := by
  have H := ExteriorNewton.nilpotent_of_traces (evenMat N) (actual_trace_power N)
  rw [Fintype.card_fin] at H
  have E := congrArg (fun M : Matrix (Fin N) (Fin N) (evenAlg N) =>
    M.map (evenAlg N).val.toRingHom) H
  rw [Matrix.map_pow, actual_map, Matrix.map_zero _ (map_zero _), ← pow_mul] at E
  exact E

theorem actual_centered_nilpotence (N : ℕ) :
  centered N^(2*N)=0 := by
  rw [all_centered_even_powers, actual_odd_matrix_nilpotence]

theorem actual_word_cutoff (N k : ℕ) (hk : 2*N≤k) :
  mat N^k=0 ∧ centered N^k=0 := by
  have E : k=2*N+(k-2*N) := by omega
  constructor
  · conv_lhs => rw [E,pow_add,actual_odd_matrix_nilpotence,zero_mul]
  · conv_lhs => rw [E,pow_add,actual_centered_nilpotence,zero_mul]

theorem actual_trace_cutoff (N k : ℕ) (hk : 2*N≤k) :
  traceWord N k=0 ∧ trace (centered N^k)=0 := by
  obtain ⟨h,hc⟩ := actual_word_cutoff N k hk
  simp [traceWord,h,hc]

#print axioms actual_odd_matrix_nilpotence
#print axioms actual_centered_nilpotence
#print axioms actual_trace_cutoff
end AdS5CFT4.SUSY.FermionicTraceRank
