import AdS5CFT4.Perturbative.BETHEFiniteGUniqueBranch

/-! Actual dependence of the complete physical BES two-magnon phase
on the coupling, not just continuous momentum at fixed coupling.
The original Bessel coefficient's infinite thermal integral is
dominated locally in g, then the full charge series is uniformly
summable on compact coupling intervals at a fixed physical chart p.
No mirror continuation or complex g statement. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set Filter MagnonRep
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem coefficient_continuous(n m:ℕ):Continuous (fun g=>allCoefficient g n m):=by
  unfold allCoefficient
  apply Continuous.const_mul
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t=>4*(|g|+1)^2*boseMoment 1 t)
  · exact Filter.Eventually.of_forall (fun a=>(allKernel_meas a n m).aestronglyMeasurable)
  · filter_upwards [Metric.ball_mem_nhds g zero_lt_one] with a A
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    have G:|a|≤|g|+1:=by
      have J:|a-g|<1:=by simpa [Real.dist_eq] using A
      have E:|a|≤|a-g|+|g|:=by simpa using abs_add_le (a-g) g
      linarith
    have F:g^2≥0:=sq_nonneg _
    have Q:a^2≤(|g|+1)^2:=by rw [←sq_abs a];exact pow_le_pow_left₀ (abs_nonneg _) G 2
    exact (allKernel_bound a n m T).trans (mul_le_mul_of_nonneg_right (by linarith) (bose_nonneg 1 T))
  · exact (bose_L1 1 (by decide)).const_mul _
  · exact ae_of_all _ (fun t=>by
      have A:Continuous (fun a:ℝ=>allKernel a n m t):=by
        unfold allKernel
        exact (((allJ_cont (n+1)).comp (continuous_id.mul continuous_const)).mul
          ((allJ_cont (m+1)).comp (continuous_id.mul continuous_const))).div_const _
      exact (A.continuousAt (x:=g)).tendsto)

theorem charge_g_cont(p:ℝ)(n:ℕ):Continuous (fun g=>chargeReal g p n):=by
  have A:Continuous (fun g=>energy g p):=by unfold energy;fun_prop
  have R:Continuous (fun g=>amplitude g p):=by
    unfold amplitude ρ
    exact continuous_id.mul (continuous_const.div (continuous_const.add A)
      (fun g=>by change 1+energy g p≠0;linarith [energy_ge_one g p]))
  unfold chargeReal
  exact ((((R.pow (n+1)).const_mul 2).mul continuous_const).div_const _)

theorem pairTerm_g_cont(p:ℝ)(k:ℕ×ℕ):Continuous (fun g=>allTerm g p (-p) k):=by
  unfold allTerm chargeWedge
  split
  · exact (coefficient_continuous k.1 k.2).mul
      (((charge_g_cont p k.1).mul (charge_g_cont (-p) k.2)).sub
        ((charge_g_cont (-p) k.1).mul (charge_g_cont p k.2)))
  · exact continuous_const

theorem theta_g_cont(G p:ℝ)(G0:0≤G)(P:|p|≤BetheFiniteG.radius G):
    ContinuousOn (fun g=>theta g p (-p)) (Icc (-G) G):=by
  have S:Summable (fun n:ℕ=>(1/2:ℝ)^(n+1)):=by
    simpa only [pow_succ] using (summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ))
      (by norm_num:(1/2:ℝ)<1)).mul_right (1/2)
  have A:=S.mul_of_nonneg S (fun _=>by positivity) (fun _=>by positivity)
  unfold theta
  apply continuousOn_tsum (fun k=>(pairTerm_g_cont p k).continuousOn)
    (A.mul_left (64*G^2*zeta 2))
  intro k g Hg
  have H:|g|≤G:=abs_le.mpr Hg
  have R:chargeRadius g p (-p)≤1/2:=by
    unfold chargeRadius
    apply max_le
    · exact amp_small_chart H P
    · exact amp_small_chart H (by rwa [abs_neg])
  have R0:=chargeRadius_nonneg g p (-p)
  have Q:g^2≤G^2:=by rw [←sq_abs g];exact pow_le_pow_left₀ (abs_nonneg _) H 2
  have Z:0≤zeta 2:=(zetaPos (s:=2) (by decide)).le
  rw [Real.norm_eq_abs]
  calc
    _≤64*g^2*zeta 2*(chargeRadius g p (-p))^(k.1+1)*(chargeRadius g p (-p))^(k.2+1):=
      allTerm_bound _ _ _ _
    _≤64*G^2*zeta 2*((1/2:ℝ)^(k.1+1)*(1/2:ℝ)^(k.2+1)):=by
      rw [mul_assoc]
      gcongr

end AdS5CFT4.Perturbative.BES

namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set BES MagnonRep

theorem scattering_g_cont(G p:ℝ)(G0:0≤G)(P:|p|≤radius G):
    ContinuousOn (fun g=>scatteringAngle g p) (Icc (-G) G):=by
  have R:|p|≤1:=P.trans (radius_le_one G0)
  have A:Continuous (fun g=>energy g p):=by unfold energy;fun_prop
  have E:(∀g:ℝ,energy g p*Real.cos (p/2)≠0):=fun g=>
    mul_ne_zero (energy_pos g p).ne' (by linarith [cos_small R])
  have B:Continuous (fun g=>bareAngle g p):=by
    unfold bareAngle cotRecip
    exact (continuous_arctan.comp (continuous_const.div (A.mul continuous_const) E)).const_mul _
  unfold scatteringAngle
  exact B.continuousOn.add ((theta_g_cont G p G0 P).const_mul 2)

#print axioms AdS5CFT4.Perturbative.BES.coefficient_continuous
#print axioms AdS5CFT4.Perturbative.BES.theta_g_cont
#print axioms scattering_g_cont
end AdS5CFT4.Perturbative.BetheFiniteG
