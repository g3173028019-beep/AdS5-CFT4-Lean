import AdS5CFT4.Perturbative.BETHEFiniteGContinuousBranch
import AdS5CFT4.Perturbative.SL2FiniteGPhysicalRoot

/-! True opposite-momentum SL(2) branch with fixed positive mode
on a compact finite-coupling interval. Unlike SU2, the Bethe count
adds the phase, with the actual rational Zhukovsky correction and
opposite dressing. This is the asymptotic equation of the physical
SL2 sector, not the full finite-length QSC or its wrapping. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Set Filter
open scoped Topology

theorem SL2_g_cont(G p:ℝ)(G0:0≤G)(P:|p|≤radius G):
    ContinuousOn (fun g=>anglePairSL2 g p) (Icc (-G) G):=by
  have A:Continuous (fun g=>energy g p):=by unfold energy;fun_prop
  have R:Continuous (fun g=>amplitude g p):=by
    unfold amplitude ρ
    exact continuous_id.mul (continuous_const.div (continuous_const.add A)
      (fun g=>by change 1+energy g p≠0;linarith [energy_ge_one g p]))
  have N:Continuous (fun g=>extraNum g p):=by unfold extraNum;exact (R.pow 2).mul continuous_const
  have D:Continuous (fun g=>extraDen g p):=by unfold extraDen;exact continuous_const.add ((R.pow 2).mul continuous_const)
  have J:ContinuousOn (fun g=>extraNum g p/extraDen g p) (Icc (-G) G):=
    N.continuousOn.div D.continuousOn (fun g Hg=>by
      have T:=extraDen_lb (amp_small_chart (abs_le.mpr Hg) P)
      linarith)
  unfold anglePairSL2
  change ContinuousOn (fun g=>scatteringAngle g p-4*theta g p (-p)+
    4*Real.arctan (extraNum g p/extraDen g p)) (Icc (-G) G)
  exact ((scattering_g_cont G p G0 P).sub ((theta_g_cont G p G0 P).const_mul 4)).add
    ((Real.continuous_arctan.comp_continuousOn J).const_mul 4)

theorem capSL2_uniform{g G:ℝ}(H:|g|≤G):capSL2 g≤capSL2 G:=by
  have A:=totalCap_uniform H
  have B:pairCap g≤pairCap G:=
    (pairMajor_summable g).tsum_le_tsum (pairMajor_uniform H) (pairMajor_summable G)
  have C:=ampCap_uniform H
  unfold capSL2 extraCap
  linarith

theorem SL2_root_difference{g h G p q:ℝ}(H:|g|≤G)
    (P:|p|≤radius G)(Q:|q|≤radius G)(L:ℕ)
    (E:countSL2 g L p=countSL2 h L q):
    ((L:ℝ)-capSL2 G)*|p-q|≤|anglePairSL2 g q-anglePairSL2 h q|:=by
  have T:(L:ℝ)*(p-q)=anglePairSL2 h q-anglePairSL2 g p:=by unfold countSL2 at E;linarith
  have J:(L:ℝ)*|p-q|=|anglePairSL2 g p-anglePairSL2 h q|:=by
    rw [abs_sub_comm (anglePairSL2 g p),←T,abs_mul,abs_of_nonneg (show 0≤(L:ℝ) from Nat.cast_nonneg _)]
  have U:=anglePairSL2_lip H P Q
  have V:=mul_le_mul_of_nonneg_right (capSL2_uniform H) (abs_nonneg (p-q))
  have A:|anglePairSL2 g p-anglePairSL2 h q|≤
      |anglePairSL2 g p-anglePairSL2 g q|+|anglePairSL2 g q-anglePairSL2 h q|:=by
    simpa only [sub_add_sub_cancel] using abs_add_le
      (anglePairSL2 g p-anglePairSL2 g q) (anglePairSL2 g q-anglePairSL2 h q)
  nlinarith only [J,U,V,A]

theorem SL2_selector_cont(G:ℝ)(G0:0≤G)(L n:ℕ)(K:capSL2 G<(L:ℝ))
    (branch:ℝ→ℝ)(B:∀g∈Icc (-G) G,|branch g|≤radius G ∧
      countSL2 g L (branch g)=2*π*(n:ℝ)):
    ContinuousOn branch (Icc (-G) G):=by
  intro g Hg
  rw [Metric.continuousWithinAt_iff]
  intro ε E
  have C0:ContinuousWithinAt (fun a=>anglePairSL2 a (branch g)) (Icc (-G) G) g:=
    (SL2_g_cont G (branch g) G0 (B g Hg).1) g Hg
  rw [Metric.continuousWithinAt_iff] at C0
  obtain ⟨δ,D,J⟩:=C0 (ε*((L:ℝ)-capSL2 G)) (mul_pos E (sub_pos.mpr K))
  refine ⟨δ,D,?_⟩
  intro a A H
  have F:=J A H
  rw [Real.dist_eq] at F ⊢
  have N:=SL2_root_difference (g:=a) (h:=g) (G:=G) (abs_le.mpr A)
    (B a A).1 (B g Hg).1 L ((B a A).2.trans (B g Hg).2.symm)
  by_contra! X
  have Y:=mul_le_mul_of_nonneg_left X (sub_nonneg.mpr K.le)
  nlinarith only [N,F,Y]

theorem actual_SL2_continuous_branch(G:ℝ)(G0:0≤G)(L n:ℕ)(N:0<n)
    (K:capSL2 G<(L:ℝ))(T:2*π*(n:ℝ)<((L:ℝ)-capSL2 G)*radius G):
    ∃ branch:ℝ→ℝ,ContinuousOn branch (Icc (-G) G) ∧
      ∀g∈Icc (-G) G,branch g∈pairChart G ∧ 0<branch g ∧
        countSL2 g L (branch g)=2*π*(n:ℝ) ∧ rootSL2 g L (branch g):=by
  classical
  let S:=Icc (-G) G
  have H(g:ℝ)(Hg:g∈S):∃p:ℝ,p∈pairChart G ∧ 0<p ∧
    countSL2 g L p=2*π*(n:ℝ) ∧ rootSL2 g L p:=
    (unique_SL2_root (abs_le.mpr Hg) L n N ((capSL2_uniform (abs_le.mpr Hg)).trans_lt K)
      (T.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left (capSL2_uniform (abs_le.mpr Hg)) _)
        (radius_pos G0).le))).exists
  let branch:ℝ→ℝ:=fun g=>if Hg:g∈S then Classical.choose (H g Hg) else 0
  have B(g:ℝ)(Hg:g∈S):branch g∈pairChart G ∧ 0<branch g ∧
      countSL2 g L (branch g)=2*π*(n:ℝ) ∧ rootSL2 g L (branch g):=by
    unfold branch
    rw [dif_pos Hg]
    exact Classical.choose_spec (H g Hg)
  refine ⟨branch,?_,B⟩
  apply SL2_selector_cont G G0 L n K
  intro g Hg
  exact ⟨pairChart_closed_bound (B g Hg).1,(B g Hg).2.2.1⟩

#print axioms SL2_g_cont
#print axioms SL2_root_difference
#print axioms actual_SL2_continuous_branch
end AdS5CFT4.Perturbative.BetheFiniteG
