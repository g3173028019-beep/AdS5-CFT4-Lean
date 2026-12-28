import AdS5CFT4.Perturbative.SL2FiniteGContinuousBranch

/-! For the genuine all-charge phase, the momentum derivative of each
term is jointly continuous in coupling and momentum. Only the charge
wedge is differentiated (the actual thermal coefficient need only be
continuous in the coupling). The physical derivative series then has
a summable uniform majorant, rather than a fitted finite-g Gaudin. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem joint_energy_smooth:ContDiff ℝ 1 (fun z:ℝ×ℝ=>energy z.1 z.2):=by
  unfold energy
  exact (by fun_prop:ContDiff ℝ 1 (fun z:ℝ×ℝ=>1+16*z.1^2*Real.sin (z.2/2)^2)).sqrt
    (fun z=>by positivity)

theorem joint_charge_smooth(n:ℕ):ContDiff ℝ 1 (fun z:ℝ×ℝ=>chargeReal z.1 z.2 n):=by
  have A:ContDiff ℝ 1 (fun z:ℝ×ℝ=>amplitude z.1 z.2):=by
    unfold amplitude ρ
    exact contDiff_fst.mul ((by fun_prop:ContDiff ℝ 1 (fun z:ℝ×ℝ=>4*Real.sin (z.2/2))).div
      (contDiff_const.add joint_energy_smooth) (fun z=>by change 1+energy z.1 z.2≠0;linarith [energy_ge_one z.1 z.2]))
  unfold chargeReal
  exact ((contDiff_const.mul (A.pow (n+1))).mul (by fun_prop)).div_const _

theorem wedge_pair_smooth(n m:ℕ):ContDiff ℝ 1 (fun z:ℝ×ℝ=>chargeWedge z.1 z.2 (-z.2) n m):=by
  have N:ContDiff ℝ 1 (fun z:ℝ×ℝ=>(z.1,-z.2)):=by fun_prop
  unfold chargeWedge
  exact ((joint_charge_smooth n).mul ((joint_charge_smooth m).comp N)).sub
    (((joint_charge_smooth n).comp N).mul (joint_charge_smooth m))

/-- A genuine partial derivative evaluated along the momentum direction,
not an assumed differentientiable map of the second variable. -/
theorem partial_momentum_cont(f:ℝ×ℝ→ℝ)(F:ContDiff ℝ 1 f):
    Continuous (fun z:ℝ×ℝ=>deriv (fun p=>f (z.1,p)) z.2):=by
  have E(z:ℝ×ℝ):deriv (fun p=>f (z.1,p)) z.2=fderiv ℝ f z (0,1):=by
    have A:HasDerivAt (fun p:ℝ=>(z.1,p)) (0,1) z.2:=(hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((F.differentiable (by decide) z).hasFDerivAt.comp_hasDerivAt_of_eq z.2 A (by simp)).deriv
  simp_rw [E]
  exact (F.continuous_fderiv (by decide)).clm_apply continuous_const

theorem pair_term_partial_cont(k:ℕ×ℕ):
    Continuous (fun z:ℝ×ℝ=>deriv (fun p=>allTerm z.1 p (-p) k) z.2):=by
  by_cases H:k.1<k.2
  · have E(z:ℝ×ℝ):deriv (fun p=>allTerm z.1 p (-p) k) z.2=
      allCoefficient z.1 k.1 k.2*deriv (fun p=>chargeWedge z.1 p (-p) k.1 k.2) z.2:=by
      have A:(Differentiable ℝ (fun p=>chargeWedge z.1 p (-p) k.1 k.2)):=
        ((wedge_pair_smooth k.1 k.2).comp
          (by fun_prop:ContDiff ℝ 1 (fun p:ℝ=>(z.1,p)))).differentiable (by decide)
      simpa only [allTerm,H,if_true] using ((A z.2).hasDerivAt.const_mul (allCoefficient z.1 k.1 k.2)).deriv
    simp_rw [E]
    exact ((coefficient_continuous k.1 k.2).comp continuous_fst).mul (partial_momentum_cont _ (wedge_pair_smooth k.1 k.2))
  · simp [allTerm,H,continuous_const]

theorem actual_pair_momentum_jet_cont(G:ℝ):
    ContinuousOn (fun z:ℝ×ℝ=>deriv (fun p=>theta z.1 p (-p)) z.2)
      (Icc (-G) G ×ˢ pairChart G):=by
  have E(z:ℝ×ℝ)(Z:z∈Icc (-G) G ×ˢ pairChart G):
      deriv (fun p=>theta z.1 p (-p)) z.2=
      ∑'k:ℕ×ℕ,deriv (fun p=>allTerm z.1 p (-p) k) z.2:=
    (actual_pair_derivative (abs_le.mpr Z.1) Z.2).deriv
  apply ContinuousOn.congr ?_ E
  apply continuousOn_tsum (fun k=>(pair_term_partial_cont k).continuousOn) (pairMajor_summable G)
  intro k z Z
  exact (actual_pair_deriv_bound (abs_le.mpr Z.1) Z.2 k).trans (BetheFiniteG.pairMajor_uniform (abs_le.mpr Z.1) k)

#print axioms pair_term_partial_cont
#print axioms actual_pair_momentum_jet_cont
end AdS5CFT4.Perturbative.BES
