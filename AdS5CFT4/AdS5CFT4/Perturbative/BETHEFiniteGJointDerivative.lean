import AdS5CFT4.Perturbative.BETHEFiniteGPairDerivative

/-! Genuine joint two-momentum derivative of the complete BES physical
phase on the compact-coupling exterior chart. Use the measured charge
Lipschitz estimates to dominate the Fréchet derivatives in the product
sup norm. No explicit derivative expansion or formal interchange. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Filter Set
open scoped Topology

def jointChart(G:ℝ):Set (ℝ×ℝ):=pairChart G ×ˢ pairChart G
def jointTerm(g:ℝ)(k:ℕ×ℕ)(z:ℝ×ℝ):ℝ:=allTerm g z.1 z.2 k

theorem jointTerm_differentiable(g:ℝ)(k:ℕ×ℕ):
    Differentiable ℝ (jointTerm g k):=by
  by_cases H:k.1<k.2
  · unfold jointTerm allTerm chargeWedge
    simp only [H,if_true]
    have A:Differentiable ℝ (fun z:ℝ×ℝ=>chargeReal g z.1 k.1):=(charge_differentiable g k.1).comp differentiable_fst
    have B:Differentiable ℝ (fun z:ℝ×ℝ=>chargeReal g z.2 k.2):=(charge_differentiable g k.2).comp differentiable_snd
    have C:Differentiable ℝ (fun z:ℝ×ℝ=>chargeReal g z.2 k.1):=(charge_differentiable g k.1).comp differentiable_snd
    have D:Differentiable ℝ (fun z:ℝ×ℝ=>chargeReal g z.1 k.2):=(charge_differentiable g k.2).comp differentiable_fst
    exact ((A.mul B).sub (C.mul D)).const_mul _
  · unfold jointTerm allTerm
    simp only [H,if_false]
    exact differentiable_const _

theorem product_charge_joint {g p q x y d:ℝ}
    (P:|amplitude g p| ≤ 1/2)(Q:|amplitude g q| ≤ 1/2)
    (X:|amplitude g x| ≤ 1/2)(Y:|amplitude g y| ≤ 1/2)
    (A:|p-x| ≤ d)(B:|q-y| ≤ d)(n m:ℕ):
    |chargeReal g p n*chargeReal g q m-chargeReal g x n*chargeReal g y m| ≤
      2*(2*ampCap g+1)*(1/2:ℝ)^n*(1/2:ℝ)^m*d:=by
  let a:=chargeReal g p n
  let b:=chargeReal g q m
  let c:=chargeReal g x n
  let e:=chargeReal g y m
  have C0:0 ≤ 2*ampCap g+1:=by unfold ampCap;positivity
  have d0:0 ≤ d:=(abs_nonneg _).trans A
  change |a*b-c*e| ≤ _
  rw [show a*b-c*e=(a-c)*b+c*(b-e) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have U:|a-c| ≤ (2*ampCap g+1)*(1/2:ℝ)^n*d:=
    (charge_diff P X n).trans (mul_le_mul_of_nonneg_left A (by positivity))
  have V:|b-e| ≤ (2*ampCap g+1)*(1/2:ℝ)^m*d:=
    (charge_diff Q Y m).trans (mul_le_mul_of_nonneg_left B (by positivity))
  exact (add_le_add (mul_le_mul U (charge_half_bound Q m) (abs_nonneg _) (by positivity))
    (mul_le_mul (charge_half_bound X n) V (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem jointTerm_diff {g G:ℝ}(H:|g| ≤ G)(k:ℕ×ℕ)
    {p q:ℝ×ℝ}(P:p∈jointChart G)(Q:q∈jointChart G):
    |jointTerm g k p-jointTerm g k q| ≤ pairMajor g k*‖p-q‖:=by
  have A:=amp_small_chart H (pairChart_closed_bound P.1)
  have B:=amp_small_chart H (pairChart_closed_bound P.2)
  have C:=amp_small_chart H (pairChart_closed_bound Q.1)
  have D:=amp_small_chart H (pairChart_closed_bound Q.2)
  have L:|p.1-q.1| ≤ ‖p-q‖:=norm_fst_le (p-q)
  have R:|p.2-q.2| ≤ ‖p-q‖:=norm_snd_le (p-q)
  have Z:0 ≤ zeta 2:=(zetaPos (s:=2) (by decide)).le
  rcases k with ⟨n,m⟩
  unfold jointTerm allTerm
  split
  · rw [←mul_sub,abs_mul]
    unfold chargeWedge
    rw [sub_sub_sub_comm]
    have U:=product_charge_joint A B C D L R n m
    have V:=product_charge_joint B A D C R L n m
    refine (mul_le_mul (allCoefficient_bound g n m) ((abs_sub _ _).trans (add_le_add U V))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold pairMajor pairWeight
    ring
  · simp only [sub_self,abs_zero]
    exact mul_nonneg (pairMajor_nonneg g (n,m)) (norm_nonneg _)

theorem actual_joint_deriv_bound {g G:ℝ}(H:|g| ≤ G)
    {p:ℝ×ℝ}(P:p∈jointChart G)(k:ℕ×ℕ):
    ‖fderiv ℝ (jointTerm g k) p‖ ≤ pairMajor g k:=by
  have S:IsOpen (jointChart G):=(pairChart_open _).prod (pairChart_open _)
  have L:LipschitzOnWith ⟨pairMajor g k,pairMajor_nonneg g k⟩ (jointTerm g k) (jointChart G):=
    LipschitzOnWith.of_dist_le_mul (fun x X y Y=>by
      rw [Real.dist_eq,dist_eq_norm]
      change |jointTerm g k x-jointTerm g k y| ≤ pairMajor g k*‖x-y‖
      exact jointTerm_diff H k X Y)
  exact norm_fderiv_le_of_lipschitzOn ℝ (S.mem_nhds P) L

theorem actual_joint_BES_derivative {g G:ℝ}(H:|g| ≤ G)
    {p:ℝ×ℝ}(P:p∈jointChart G):
    HasFDerivAt (fun z=>theta g z.1 z.2)
      (∑'k:ℕ×ℕ,fderiv ℝ (jointTerm g k) p) p:=by
  have S:IsOpen (jointChart G):=(pairChart_open _).prod (pairChart_open _)
  have C:IsPreconnected (jointChart G):=(pairChart_connected _).prod (pairChart_connected _)
  unfold theta
  exact hasFDerivAt_tsum_of_isPreconnected (pairMajor_summable g) S C
    (fun k z _=>(jointTerm_differentiable g k z).hasFDerivAt)
    (fun k z Z=>actual_joint_deriv_bound H Z k) P (allPhase_summable g p.1 p.2) P

#print axioms actual_joint_BES_derivative
end AdS5CFT4.Perturbative.BES
