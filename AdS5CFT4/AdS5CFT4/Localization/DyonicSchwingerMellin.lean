import AdS5CFT4.Localization.DyonicSchwingerGamma
/-! A genuine summed positive-domain triple Laplace representation
of a convergent family of the proposed line-defect automorphic
building blocks, with u₂=2 and arbitrary u₁,u₃>0.
The unrestricted analytic continuation and finite-rank generating
kernel B_N are separate inputs, not proved by this convergence theorem. -/
noncomputable section
open Real MeasureTheory UpperHalfPlane Matrix EisensteinSeries Set
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.Localization.DyonicSchwinger
open IIBR4Lattice DGWLattice

theorem gamma_norm_read{u a:ℝ}(U:0<u)(A:0<a):
    (∫t,‖gammaWeight u a t‖ ∂posMeasure)=a^(-u):=by
  rw [←gamma_read U A]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
  have G:=Gamma_pos_of_pos U
  rw [Real.norm_of_nonneg]
  unfold gammaWeight
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg T.out.le _) (exp_pos _).le) G.le

theorem gamma_norm_mode(ρ:SL(2,ℤ))(z:ℍ)(u:Triple)(U:0<u.1)(V:0<u.2.1)(W:0<u.2.2)(v:Lattice):
    (∫t,‖gammaMode ρ z u t v‖ ∂tripleMeasure)=powerMode ρ z u v:=by
  unfold powerMode
  by_cases H:pairing (charge ρ) v=0
  · simp [gammaMode,heat,H]
  · have A:=scales_positive ρ z v H
    simp_rw [gamma_factor ρ z u _ v H,norm_mul]
    rw [integral_prod_mul (fun t:ℝ↦‖gammaWeight u.1 (a1 ρ z) t‖) (fun w:ℝ×ℝ↦‖gammaWeight u.2.1 (a2 z v) w.1‖*‖gammaWeight u.2.2 (a3 ρ z v) w.2‖),
      integral_prod_mul (fun t:ℝ↦‖gammaWeight u.2.1 (a2 z v) t‖) (fun t:ℝ↦‖gammaWeight u.2.2 (a3 ρ z v) t‖),
      gamma_norm_read U A.1,gamma_norm_read V A.2.1,gamma_norm_read W A.2.2,if_neg H]
    ring

def gammaCap(ρ:SL(2,ℤ))(z:ℍ)(u1 u3:ℝ):ℝ:=
  (a1 ρ z)^(-u1)*(π^2/cost z (charge ρ))^(-u3)

theorem power_bound(ρ:SL(2,ℤ))(z:ℍ){u1 u3:ℝ}(U:0<u1)(W:0<u3)(v:Lattice):
    0  ≤  powerMode ρ z (u1,2,u3) v ∧
    powerMode ρ z (u1,2,u3) v  ≤ 
      (gammaCap ρ z u1 u3*z.im^2/π^2)*‖eisSummand 4 v z‖:=by
  have D:=cost_strict z _ (charge_nonzero ρ)
  have Y:=z.im_pos
  unfold powerMode
  by_cases H:pairing (charge ρ) v=0
  · rw [if_pos H]
    refine ⟨le_rfl,?_⟩
    unfold gammaCap a1
    positivity
  · rw [if_neg H]
    have A:=scales_positive ρ z v H
    have V:v≠0:=by intro E;apply H;subst v;simp [pairing]
    have B:=cost_strict z v V
    have P:1  ≤  |(pairing (charge ρ) v:ℝ)|:=by exact_mod_cast Int.one_le_abs H
    have M:1  ≤  (pairing (charge ρ) v:ℝ)^2:=by rw [←sq_abs];exact one_le_pow₀ P
    have L:π^2/cost z (charge ρ)  ≤  a3 ρ z v:=by
      unfold a3
      apply div_le_div_of_nonneg_right _ D.le
      simpa using mul_le_mul_of_nonneg_left M (sq_nonneg π)
    have E:=rpow_le_rpow_of_nonpos (show 0<π^2/cost z (charge ρ) by positivity) L (neg_nonpos.mpr W.le)
    refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg A.1.le _) (Real.rpow_nonneg A.2.1.le _)) (Real.rpow_nonneg A.2.2.le _),?_⟩
    calc
      _ ≤  (a1 ρ z)^(-u1)*(a2 z v)^(-2:ℝ)*(π^2/cost z (charge ρ))^(-u3):=by
        exact mul_le_mul_of_nonneg_left E (mul_nonneg (Real.rpow_nonneg A.1.le _) (Real.rpow_nonneg A.2.1.le _))
      _=_:=by
        unfold gammaCap a2
        rw [rpow_neg B.le,rpow_two,cost_explicit]
        unfold eisSummand
        simp only [norm_zpow]
        norm_num
        have R:‖(v 0:ℂ)*(z:ℂ)+v 1‖≠0:=norm_ne_zero_iff.mpr (linear_nonzero z v V)
        field_simp [R,Y.ne',pi_ne_zero] <;>ring

theorem power_sum(ρ:SL(2,ℤ))(z:ℍ){u1 u3:ℝ}(U:0<u1)(W:0<u3):
    Summable (powerMode ρ z (u1,2,u3)):=
  ((summable_norm_eisSummand (k:=4) (by decide) z).mul_left
    (gammaCap ρ z u1 u3*z.im^2/π^2)).of_nonneg_of_le
      (fun v↦(power_bound ρ z U W v).1) (fun v↦(power_bound ρ z U W v).2)

theorem actual_gamma_lift(ρ:SL(2,ℤ))(z:ℍ){u1 u3:ℝ}(U:0<u1)(W:0<u3):
    (∫t:Triple,tripleWeight (u1,2,u3) t*theta ρ z t.1 t.2.1 t.2.2 ∂tripleMeasure)=
      ∑'v,powerMode ρ z (u1,2,u3) v:=by
  have A:Summable (fun v:Lattice↦∫t,‖gammaMode ρ z (u1,2,u3) t v‖ ∂tripleMeasure):=by
    simp_rw [gamma_norm_mode ρ z (u1,2,u3) U (by norm_num : (0:ℝ)<2) W]
    exact power_sum ρ z U W
  have B(v:Lattice):Integrable (fun t↦gammaMode ρ z (u1,2,u3) t v) tripleMeasure:=
    mode_integrable ρ z (u1,2,u3) U (by norm_num) W v
  simp_rw [←triple_actual ρ z (u1,2,u3) U (by norm_num : (0:ℝ)<2) W]
  rw [integral_tsum_of_summable_integral_norm B A]
  apply integral_congr_ae
  filter_upwards with t
  unfold gammaMode theta
  rw [tsum_mul_left]

#print axioms power_sum
#print axioms actual_gamma_lift
end AdS5CFT4.Localization.DyonicSchwinger
