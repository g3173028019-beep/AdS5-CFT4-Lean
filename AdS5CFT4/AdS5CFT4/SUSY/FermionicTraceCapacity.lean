import AdS5CFT4.SUSY.FermionicTraceExterior
/-! Finite-rank capacity of the actual trace-generated SU(N)
fermionic subalgebra. No claim that every odd primitive is
independent, nor that every invariant is a trace word. -/
noncomputable section
namespace AdS5CFT4.SUSY.FermionicTraceRank
open AdS5CFT4.Protected.FermionTrace Matrix Finset
open scoped Classical BigOperators

def traceAlg (N : ℕ) : Subalgebra ℂ (Fock N) :=
  Algebra.adjoin ℂ (Set.range (fun k : ℕ => trace (centered N^(k+1))))

lemma traceAlg_subset (N : ℕ) (hN : 0<N) :
  traceAlg N ≤ (actualExterior N).range := by
  apply Algebra.adjoin_le
  rintro _ ⟨k,rfl⟩
  exact positive_trace_in_range N (k+1) hN (by omega)

lemma oddWord_mem (N : ℕ) (i : Fin (N-1)) :
  oddWord N i ∈ traceAlg N := by
  unfold oddWord traceAlg
  apply Algebra.subset_adjoin
  refine ⟨2*(i.val+1),?_⟩
  exact all_higher_odd_center_independent N i.val

lemma linear_mem (N : ℕ) (v : Fin (N-1)→ℂ) : oddLin N v ∈ traceAlg N := by
  change (∑ i, v i • oddWord N i) ∈ traceAlg N
  exact Subalgebra.sum_mem _ (fun i _ => Subalgebra.smul_mem _ (oddWord_mem N i) _)

theorem actual_range (N : ℕ) (hN : 0<N) :
  (actualExterior N).range = traceAlg N := by
  apply le_antisymm _ (traceAlg_subset N hN)
  rintro _ ⟨x,rfl⟩
  change actualExterior N x ∈ traceAlg N
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
  | ι v => rw [actualExterior,ExteriorAlgebra.lift_ι_apply]; exact linear_mem N v
  | mul x y hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy

theorem trace_capacity (N : ℕ) (hN : 0<N) :
  Module.finrank ℂ (traceAlg N) ≤ 2^(N-1) := by
  let b := (Pi.basisFun ℂ (Fin (N-1))).ExteriorAlgebra
  letI : Module.Finite ℂ (ExteriorAlgebra ℂ (Fin (N-1)→ℂ)) := Module.Finite.of_basis b
  have E := LinearMap.finrank_range_le (actualExterior N).toLinearMap
  change Module.finrank ℂ ((actualExterior N).range) ≤ _ at E
  rw [actual_range N hN] at E
  rw [Module.finrank_eq_card_basis b, Fintype.card_finset, Fintype.card_fin] at E
  exact E

#print axioms actual_range
#print axioms trace_capacity
end AdS5CFT4.SUSY.FermionicTraceRank
