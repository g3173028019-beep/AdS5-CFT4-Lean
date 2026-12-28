import AdS5CFT4.Perturbative.BESPhysicalMomentumJetContinuity

/-! Joint continuity in g and the physical opposite-momentum pair
of the full undifferentiated BES phase. This is needed for physical
hexagon factors evaluated on the moving same-mode state. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MagnonRep

theorem joint_pair_term_cont(k:ℕ×ℕ):
    Continuous (fun z:ℝ×ℝ=>allTerm z.1 z.2 (-z.2) k):=by
  by_cases H:k.1<k.2
  · simp only [allTerm,H,if_true]
    exact ((coefficient_continuous k.1 k.2).comp continuous_fst).mul (wedge_pair_smooth k.1 k.2).continuous
  · simp [allTerm,H,continuous_const]

theorem theta_joint_pair_cont(G:ℝ)(G0:0≤G):
    ContinuousOn (fun z:ℝ×ℝ=>theta z.1 z.2 (-z.2)) (Icc (-G) G ×ˢ pairChart G):=by
  have S:Summable (fun n:ℕ=>(1/2:ℝ)^(n+1)):=by
    simpa only [pow_succ] using (summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ))
      (by norm_num:(1/2:ℝ)<1)).mul_right (1/2)
  have A:=S.mul_of_nonneg S (fun _=>by positivity) (fun _=>by positivity)
  unfold theta
  apply continuousOn_tsum (fun k=>(joint_pair_term_cont k).continuousOn) (A.mul_left (64*G^2*zeta 2))
  intro k z Z
  have H:|z.1|≤G:=abs_le.mpr Z.1
  have P:|z.2|≤BetheFiniteG.radius G:=pairChart_closed_bound Z.2
  have R:chargeRadius z.1 z.2 (-z.2)≤1/2:=by
    unfold chargeRadius
    exact max_le (amp_small_chart H P) (amp_small_chart H (by rwa [abs_neg]))
  have R0:=chargeRadius_nonneg z.1 z.2 (-z.2)
  have Q:z.1^2≤G^2:=by rw [←sq_abs z.1];exact pow_le_pow_left₀ (abs_nonneg _) H 2
  have V:0≤zeta 2:=(zetaPos (s:=2) (by decide)).le
  rw [Real.norm_eq_abs]
  calc
    _≤64*z.1^2*zeta 2*(chargeRadius z.1 z.2 (-z.2))^(k.1+1)*(chargeRadius z.1 z.2 (-z.2))^(k.2+1):=
      allTerm_bound _ _ _ _
    _≤64*G^2*zeta 2*((1/2:ℝ)^(k.1+1)*(1/2:ℝ)^(k.2+1)):=by
      rw [mul_assoc]
      gcongr

#print axioms theta_joint_pair_cont
end AdS5CFT4.Perturbative.BES
