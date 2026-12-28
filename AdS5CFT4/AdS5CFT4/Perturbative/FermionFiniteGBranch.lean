import AdS5CFT4.Perturbative.FermionFiniteGPair
import AdS5CFT4.Perturbative.SL2FiniteGContinuousBranch

/-! Same nonprotected two-fermion cyclic state, with fixed integer
mode, on an arbitrary compact coupling chart and sufficiently long
chain. This is asymptotic and not exact finite-volume QSC. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Set Filter
open scoped Topology

theorem fermion_SL2_phase_relation(g p:ℝ):
    fermionPairAngle g p=(anglePairSL2 g p-scatteringAngle g p)/2:=by
  unfold fermionPairAngle anglePairSL2
  ring

theorem fermion_g_cont(G p:ℝ)(G0:0≤G)(P:|p|≤radius G):
    ContinuousOn (fun g=>fermionPairAngle g p) (Icc (-G) G):=by
  simp_rw [fermion_SL2_phase_relation]
  exact ((SL2_g_cont G p G0 P).sub (scattering_g_cont G p G0 P)).div_const _

theorem fermionCap_uniform{g G:ℝ}(H:|g|≤G):fermionCap g≤fermionCap G:=by
  have B:pairCap g≤pairCap G:=
    (pairMajor_summable g).tsum_le_tsum (pairMajor_uniform H) (pairMajor_summable G)
  have A:=ampCap_uniform H
  unfold fermionCap extraCap
  linarith

theorem fermion_root_difference{g h G p q:ℝ}(H:|g|≤G)
    (P:|p|≤radius G)(Q:|q|≤radius G)(L:ℕ)
    (E:countF g L p=countF h L q):
    ((L:ℝ)-fermionCap G)*|p-q|≤|fermionPairAngle g q-fermionPairAngle h q|:=by
  have T:(L:ℝ)*(p-q)=fermionPairAngle h q-fermionPairAngle g p:=by unfold countF at E;linarith
  have J:(L:ℝ)*|p-q|=|fermionPairAngle g p-fermionPairAngle h q|:=by
    rw [abs_sub_comm (fermionPairAngle g p),←T,abs_mul,abs_of_nonneg (show 0≤(L:ℝ) from Nat.cast_nonneg _)]
  have U:=fermion_pair_lip H P Q
  have V:=mul_le_mul_of_nonneg_right (fermionCap_uniform H) (abs_nonneg (p-q))
  have A:|fermionPairAngle g p-fermionPairAngle h q|≤
      |fermionPairAngle g p-fermionPairAngle g q|+|fermionPairAngle g q-fermionPairAngle h q|:=by
    simpa only [sub_add_sub_cancel] using abs_add_le
      (fermionPairAngle g p-fermionPairAngle g q) (fermionPairAngle g q-fermionPairAngle h q)
  nlinarith only [J,U,V,A]

theorem fermion_selector_cont(G:ℝ)(G0:0≤G)(L n:ℕ)(K:fermionCap G<(L:ℝ))
    (branch:ℝ→ℝ)(B:∀g∈Icc (-G) G,|branch g|≤radius G ∧
      countF g L (branch g)=2*π*(n:ℝ)):
    ContinuousOn branch (Icc (-G) G):=by
  intro g Hg
  rw [Metric.continuousWithinAt_iff]
  intro ε E
  have C0:ContinuousWithinAt (fun a=>fermionPairAngle a (branch g)) (Icc (-G) G) g:=
    (fermion_g_cont G (branch g) G0 (B g Hg).1) g Hg
  rw [Metric.continuousWithinAt_iff] at C0
  obtain ⟨δ,D,J⟩:=C0 (ε*((L:ℝ)-fermionCap G)) (mul_pos E (sub_pos.mpr K))
  refine ⟨δ,D,?_⟩
  intro a A H
  have F:=J A H
  rw [Real.dist_eq] at F ⊢
  have N:=fermion_root_difference (g:=a) (h:=g) (G:=G) (abs_le.mpr A)
    (B a A).1 (B g Hg).1 L ((B a A).2.trans (B g Hg).2.symm)
  by_contra! X
  have Y:=mul_le_mul_of_nonneg_left X (sub_nonneg.mpr K.le)
  nlinarith only [N,F,Y]

theorem actual_fermion_continuous_branch(G:ℝ)(G0:0≤G)(L n:ℕ)(N:0<n)
    (K:fermionCap G<(L:ℝ))(T:2*π*(n:ℝ)<((L:ℝ)-fermionCap G)*radius G):
    ∃ branch:ℝ→ℝ,ContinuousOn branch (Icc (-G) G) ∧
      ∀g∈Icc (-G) G,branch g∈pairChart G ∧ 0<branch g ∧
        countF g L (branch g)=2*π*(n:ℝ) ∧ rootF g L (branch g):=by
  classical
  let S:=Icc (-G) G
  have H(g:ℝ)(Hg:g∈S):∃p:ℝ,p∈pairChart G ∧ 0<p ∧
    countF g L p=2*π*(n:ℝ) ∧ rootF g L p:=
    (unique_fermion_root (abs_le.mpr Hg) L n N ((fermionCap_uniform (abs_le.mpr Hg)).trans_lt K)
      (T.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left (fermionCap_uniform (abs_le.mpr Hg)) _)
        (radius_pos G0).le))).exists
  let branch:ℝ→ℝ:=fun g=>if Hg:g∈S then Classical.choose (H g Hg) else 0
  have B(g:ℝ)(Hg:g∈S):branch g∈pairChart G ∧ 0<branch g ∧
        countF g L (branch g)=2*π*(n:ℝ) ∧ rootF g L (branch g):=by
    unfold branch
    rw [dif_pos Hg]
    exact Classical.choose_spec (H g Hg)
  refine ⟨branch,?_,B⟩
  apply fermion_selector_cont G G0 L n K
  intro g Hg
  exact ⟨pairChart_closed_bound (B g Hg).1,(B g Hg).2.2.1⟩

#print axioms actual_fermion_continuous_branch
end AdS5CFT4.Perturbative.BetheFiniteG
