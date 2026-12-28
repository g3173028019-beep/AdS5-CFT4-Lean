import AdS5CFT4.Perturbative.BESPhysicalCouplingContinuity

/-! Same integer two-magnon Bethe–Yang state tracked continuously
over an entire compact interval of real couplings. The length
threshold is uniform from the actual full-BES phase Lipschitz
majorant, and the root error inequality is proved for the true
count, not a fitted branch. This is asymptotic SU2 quantization,
not the finite-length exact QSC. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Set Filter
open scoped Topology

theorem ampCap_uniform{g G:ℝ}(H:|g|≤G):ampCap g≤ampCap G:=by
  have G0:0≤G:=(abs_nonneg _).trans H
  have Q:g^2≤G^2:=by rw [←sq_abs g];exact pow_le_pow_left₀ (abs_nonneg _) H 2
  unfold ampCap
  rw [abs_of_nonneg G0]
  exact mul_le_mul H (by linarith) (by positivity) G0

theorem pairMajor_uniform{g G:ℝ}(H:|g|≤G)(k:ℕ×ℕ):pairMajor g k≤pairMajor G k:=by
  have Q:g^2≤G^2:=by rw [←sq_abs g];exact pow_le_pow_left₀ (abs_nonneg _) H 2
  have A:=ampCap_uniform H
  have Z:0≤zeta 2:=(zetaPos (s:=2) (by decide)).le
  have W1:0≤pairWeight k.1:=by unfold pairWeight;positivity
  have W2:0≤pairWeight k.2:=by unfold pairWeight;positivity
  have V:0≤ampCap g:=by unfold ampCap;positivity
  unfold pairMajor
  gcongr

theorem totalCap_uniform{g G:ℝ}(H:|g|≤G):totalCap g≤totalCap G:=by
  have Q:g^2≤G^2:=by rw [←sq_abs g];exact pow_le_pow_left₀ (abs_nonneg _) H 2
  have G0:0≤G:=(abs_nonneg _).trans H
  have V:pairCap g≤pairCap G:=
    (pairMajor_summable g).tsum_le_tsum (pairMajor_uniform H) (pairMajor_summable G)
  unfold totalCap denomCap
  rw [abs_of_nonneg G0]
  linarith

theorem true_root_difference {g h G p q:ℝ}(H:|g|≤G)
    (P:|p|≤radius G)(Q:|q|≤radius G)(L:ℕ)
    (E:count g L p=count h L q):
    ((L:ℝ)-totalCap G)*|p-q|≤|scatteringAngle g q-scatteringAngle h q|:=by
  have T:(L:ℝ)*(p-q)=scatteringAngle g p-scatteringAngle h q:=by unfold count at E;linarith
  have J:(L:ℝ)*|p-q|=|scatteringAngle g p-scatteringAngle h q|:=by
    rw [←T,abs_mul,abs_of_nonneg (show 0≤(L:ℝ) from Nat.cast_nonneg _)]
  have U:=scattering_lipschitz H P Q
  have V:=mul_le_mul_of_nonneg_right (totalCap_uniform H) (abs_nonneg (p-q))
  have A:|scatteringAngle g p-scatteringAngle h q|≤
      |scatteringAngle g p-scatteringAngle g q|+|scatteringAngle g q-scatteringAngle h q|:=by
    simpa only [sub_add_sub_cancel] using abs_add_le
      (scatteringAngle g p-scatteringAngle g q) (scatteringAngle g q-scatteringAngle h q)
  linarith

/-- Any actual selected root branch on the uniform physical chart
is forced to be continuous by the quantitative separation estimate.
The true existence and positivity of a branch are established below. -/
theorem physical_selector_cont(G:ℝ)(G0:0≤G)(L n:ℕ)(K:totalCap G<(L:ℝ))
    (branch:ℝ→ℝ)(B:∀g∈Icc (-G) G,|branch g|≤radius G ∧
      count g L (branch g)=2*π*(n:ℝ)):
    ContinuousOn branch (Icc (-G) G):=by
  intro g Hg
  rw [Metric.continuousWithinAt_iff]
  intro ε E
  have C0:ContinuousWithinAt (fun a=>scatteringAngle a (branch g)) (Icc (-G) G) g:=
    (scattering_g_cont G (branch g) G0 (B g Hg).1) g Hg
  rw [Metric.continuousWithinAt_iff] at C0
  obtain ⟨δ,D,J⟩:=C0 (ε*((L:ℝ)-totalCap G)) (mul_pos E (sub_pos.mpr K))
  refine ⟨δ,D,?_⟩
  intro a A H
  have F:=J A H
  rw [Real.dist_eq] at F ⊢
  have N:=true_root_difference (g:=a) (h:=g) (G:=G) (abs_le.mpr A)
    (B a A).1 (B g Hg).1 L ((B a A).2.trans (B g Hg).2.symm)
  by_contra! X
  have Y:=mul_le_mul_of_nonneg_left X (sub_nonneg.mpr K.le)
  nlinarith only [N,F,Y]

theorem actual_continuous_physical_branch(G:ℝ)(G0:0≤G)(L n:ℕ)(N:0<n)
    (L0:0<L)(T:4*π*(n:ℝ)/(L:ℝ)<radius G)(U:2*bound G≤(L:ℝ))
    (K:totalCap G<(L:ℝ)):
    ∃ branch:ℝ→ℝ,ContinuousOn branch (Icc (-G) G) ∧
      ∀g∈Icc (-G) G,0<branch g ∧ branch g<radius G ∧
        count g L (branch g)=2*π*(n:ℝ) ∧ root g L (branch g):=by
  classical
  let S:=Icc (-G) G
  have H(g:ℝ)(Hg:g∈S):∃p:ℝ,0<p ∧ p≤4*π*(n:ℝ)/(L:ℝ) ∧
      count g L p=2*π*(n:ℝ) ∧ root g L p ∧
      |(L:ℝ)*p-2*π*(n:ℝ)|≤4*π*(n:ℝ)*bound G/(L:ℝ):=
    true_root_uniform g G (abs_le.mpr Hg) L n N L0 T.le U
  let branch:ℝ→ℝ:=fun g=>if Hg:g∈S then Classical.choose (H g Hg) else 0
  have B(g:ℝ)(Hg:g∈S):0<branch g ∧ branch g<radius G ∧
      count g L (branch g)=2*π*(n:ℝ) ∧ root g L (branch g):=by
    unfold branch
    rw [dif_pos Hg]
    have E:=Classical.choose_spec (H g Hg)
    exact ⟨E.1,E.2.1.trans_lt T,E.2.2.1,E.2.2.2.1⟩
  refine ⟨branch,?_,B⟩
  apply physical_selector_cont G G0 L n K
  intro g Hg
  exact ⟨by rw [abs_of_pos (B g Hg).1];exact (B g Hg).2.1.le,(B g Hg).2.2.1⟩

theorem continuous_branch_energy(G:ℝ)(branch:ℝ→ℝ)
    (C:ContinuousOn branch (Icc (-G) G)):
    ContinuousOn (fun g=>2*energy g (branch g)-2) (Icc (-G) G):=by
  unfold energy
  have A:ContinuousOn (fun g:ℝ=>1+16*g^2*Real.sin (branch g/2)^2) (Icc (-G) G):=
    continuousOn_const.add (((continuous_id.continuousOn.pow 2).const_mul 16).mul
      ((Real.continuous_sin.comp_continuousOn (C.div_const 2)).pow 2))
  exact (((Real.continuous_sqrt.comp_continuousOn A).const_mul 2).sub continuousOn_const)

#print axioms true_root_difference
#print axioms actual_continuous_physical_branch
#print axioms continuous_branch_energy
end AdS5CFT4.Perturbative.BetheFiniteG
