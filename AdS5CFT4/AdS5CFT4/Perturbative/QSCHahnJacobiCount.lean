import AdS5CFT4.Perturbative.QSCHahnJacobiRoots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
/-! # Exact cardinality of actual finite-spin real simple roots
The physical Q polynomial has the roots of the independently derived
monic Jacobi polynomial. Standard algebraic closedness supplies all
roots; the positive Wronskians force real, simple and distinct roots,
with cardinality precisely S. No claim of completeness of the full
interacting Bethe eigenstate dictionary. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial

theorem jacPolyC_monic(n:ℕ):(jacPolyC n).Monic:=
  (realHahn_degree_monic n).1.2.map _
theorem jacPolyC_degree(n:ℕ):(jacPolyC n).natDegree=n:=by
  unfold jacPolyC
  rw [(realHahn_degree_monic n).1.2.natDegree_map,(realHahn_degree_monic n).1.1]
theorem jacPolyC_ne(n:ℕ):jacPolyC n≠0:=(jacPolyC_monic n).ne_zero

theorem jacPolyC_root_iff(n:ℕ)(z:ℂ):z∈(jacPolyC n).roots↔q n z=0:=by
  classical
  rw [mem_roots (jacPolyC_ne n),IsRoot.def,jacPolyC_eval,q_jacobi]
  exact ⟨fun E=>by rw [E,mul_zero],fun H=>(mul_eq_zero.mp H).resolve_left (jacScale_ne n)⟩

theorem jacPolyC_root_der_ne {n:ℕ}{z:ℂ}(H:(jacPolyC n).eval z=0):
    (jacPolyC n).derivative.eval z≠0:=by
  rw [jacPolyC_eval] at H
  have E:z=(z.re:ℂ):=by
    apply Complex.ext
    · simp
    · simp [jac_root_real H]
  rw [E,jacValue_real] at H
  have V:rValue n z.re=0:=by exact_mod_cast H
  rw [E,jacPolyC_der_real]
  exact_mod_cast jac_realRoot_derivative V

theorem jac_roots_nodup(n:ℕ):(jacPolyC n).roots.Nodup:=by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra! H
  have A:= (one_lt_rootMultiplicity_iff_isRoot (jacPolyC_ne n)).mp H
  exact jacPolyC_root_der_ne A.1 A.2

theorem jac_roots_card(n:ℕ):(jacPolyC n).roots.card=n:=by
  rw [←(IsAlgClosed.splits (jacPolyC n)).natDegree_eq_card_roots,jacPolyC_degree]

theorem physical_roots_exact(n:ℕ):
    (jacPolyC n).roots.card=n∧(jacPolyC n).roots.Nodup∧
    ∀z∈(jacPolyC n).roots,z.im=0∧qPrime n z≠0:=by
  classical
  refine ⟨jac_roots_card n,jac_roots_nodup n,?_⟩
  intro z H
  have E: q n z=0:=(jacPolyC_root_iff n z).mp H
  exact ⟨q_root_real E,q_root_simple E⟩

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.physical_roots_exact
