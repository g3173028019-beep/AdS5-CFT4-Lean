import AdS5CFT4.Perturbative.FermionHexagonTwoKinematics

/-! A realization by two actual distinct integer-mode states of
the same sufficiently long length; both graded cyclic equations
are genuine, and the normalization theorem applies with no free
spectral labels. Physical bridge sizes are restricted by the
original asymptotic three-point formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep

theorem actual_distinct_fermion_OPE_states {g G:ℝ}(Gg:0<g)(H:|g|≤G)(L n m l r:ℕ)
    (N:0<n)(M:0<m)(D:n≠m)(K:fermionCap g<(L:ℝ))
    (A:2*π*(n:ℝ)<((L:ℝ)-fermionCap g)*radius G)
    (B:2*π*(m:ℝ)<((L:ℝ)-fermionCap g)*radius G):
    ∃ p q:ℝ,p≠q ∧ rootF g L p ∧ rootF g L q ∧
      countF g L p=2*π*(n:ℝ) ∧ countF g L q=2*π*(m:ℝ) ∧
      normalizedTwo g p q L L l r=(normalizedReal g p q L L l r:ℂ) ∧
      0≤normalizedReal g p q L L l r:=by
  obtain ⟨p,P,P0,PE,PR⟩:=(unique_fermion_root H L n N K A).exists
  obtain ⟨q,Q,Q0,QE,QR⟩:=(unique_fermion_root H L m M K B).exists
  have E:p≠q:=by
    intro Z
    rw [Z,QE] at PE
    have J:(n:ℝ)=(m:ℝ):=by nlinarith [Real.pi_pos]
    exact D (Nat.cast_injective J)
  refine ⟨p,q,E,PR,QR,PE,QE,?_⟩
  exact actual_physical_two_normalization Gg H P Q P0 Q0 E L L l r K K

#print axioms actual_distinct_fermion_OPE_states
end AdS5CFT4.Perturbative.BetheFiniteG
