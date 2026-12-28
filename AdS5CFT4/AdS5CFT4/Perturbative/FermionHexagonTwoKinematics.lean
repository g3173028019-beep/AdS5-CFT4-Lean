import AdS5CFT4.Perturbative.FermionHexagonTwoNormalized

/-! The genuine opposite-momentum physical chart realizes the
nondegenerate hypotheses whenever p,q are distinct positive roots.
Thus the real normalized expression is not merely an algebraic
formula under arbitrary unconstrained spectral factors. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set BES MagnonRep FermionPartition

theorem small_positive_sin{p:ℝ}(P:p∈Ioo (0:ℝ) 1):0<Real.sin (p/2):=
  sin_pos_of_pos_of_lt_pi (by linarith [P.1]) (by linarith [P.2,Real.pi_gt_three])

theorem small_rapidity_positive(g:ℝ){p:ℝ}(P:p∈Ioo (0:ℝ) 1):0<rapidity g p:=by
  have C:0<Real.cos (p/2):=by
    have A:=cos_small (show |p|≤1 by rw [abs_of_pos P.1];exact P.2.le)
    linarith
  unfold rapidity
  exact div_pos (mul_pos (energy_pos _ _) C) (mul_pos (by norm_num) (small_positive_sin P))

theorem small_rapidity_strict(g:ℝ):StrictAntiOn (rapidity g) (Ioo (0:ℝ) 1):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x X
    exact (rapidity_jet g x (small_positive_sin X).ne').continuousAt.continuousWithinAt
  · intro x X
    have Y:x∈Ioo (0:ℝ) 1:=by simpa using X
    rw [(rapidity_jet g x (small_positive_sin Y).ne').deriv]
    exact uSlope_negative _ _ (small_positive_sin Y).ne'

theorem pair_sin_from_small{p:ℝ}(P:p∈Ioo (0:ℝ) 1)(i:Fin 2):Real.sin (pairMom p i/2)≠0:=by
  have A:=small_positive_sin P
  fin_cases i
  · simpa [pairMom] using A.ne'
  · have E:Real.sin (-p/2)≠0:=by rw [show -p/2= -(p/2) by ring,Real.sin_neg];exact neg_ne_zero.mpr A.ne'
    simpa [pairMom] using E

theorem pair_within_distinct(g:ℝ){p:ℝ}(P:p∈Ioo (0:ℝ) 1):rapidity g p≠rapidity g (-p):=by
  rw [rapidity_odd]
  linarith [small_rapidity_positive g P]

theorem pair_cross_distinct(g:ℝ){p q:ℝ}(P:p∈Ioo (0:ℝ) 1)(Q:q∈Ioo (0:ℝ) 1)(D:p≠q)
    (i j:Fin 2):rapidity g (pairMom p i)≠rapidity g (pairMom q j):=by
  have A:=small_rapidity_positive g P
  have B:=small_rapidity_positive g Q
  have C:rapidity g p≠rapidity g q:=fun E=>D ((small_rapidity_strict g).injOn P Q E)
  fin_cases i <;> fin_cases j <;> simp [pairMom,rapidity_odd]
  · exact C
  · linarith
  · linarith
  · exact C

theorem actual_physical_two_normalization {g G p q:ℝ}(Gg:0<g)(H:|g|≤G)
    (P:p∈pairChart G)(Q:q∈pairChart G)(P0:0<p)(Q0:0<q)(D:p≠q)
    (L M l m:ℕ)(KL:fermionCap g<(L:ℝ))(KM:fermionCap g<(M:ℝ)):
    normalizedTwo g p q L M l m=(normalizedReal g p q L M l m:ℂ) ∧ 0≤normalizedReal g p q L M l m:=by
  have R:=radius_le_one ((abs_nonneg _).trans H)
  have U:p∈Ioo (0:ℝ) 1:=⟨P0,P.2.trans_le R⟩
  have V:q∈Ioo (0:ℝ) 1:=⟨Q0,Q.2.trans_le R⟩
  exact actual_two_normalization Gg H P Q P0 Q0 L M l m KL KM
    (pair_sin_from_small U) (pair_sin_from_small V) (pair_within_distinct g U) (pair_within_distinct g V)
    (pair_cross_distinct g U V D)

#print axioms actual_physical_two_normalization
end AdS5CFT4.Perturbative.BetheFiniteG
