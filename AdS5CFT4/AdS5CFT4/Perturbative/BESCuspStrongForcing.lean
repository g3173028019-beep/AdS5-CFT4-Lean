import AdS5CFT4.Perturbative.BESCuspVariational
import AdS5CFT4.Perturbative.BESBesselRecurrence
import AdS5CFT4.Perturbative.BESHLReadout
/-! # Actual BES even zero-column at strong real coupling.
Derive its exact Bessel expression from the original angular
definitions, not a pointwise guessed asymptotic. Then the previously
measured real Bessel squared period and thermal weight 0≤z≤1 give a
uniform sharp-order Hilbert norm upper bound. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open AdS5CFT4.Perturbative.BES
open scoped InnerProductSpace Interval BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

theorem bessel0_recurrence(x:ℝ):bessel0 x=j1Scaled x-x^2*j2Scaled x:=by
  rw [←bessel2_poisson]
  unfold bessel0 bessel2 j1Scaled rawJ
  have H:(∫θ in (0:ℝ)..π,cos (2*x*cos θ))-(∫θ in (0:ℝ)..π,cos (2*θ)*cos (2*x*cos θ))=
      2*(∫θ in (0:ℝ)..π,sin θ^2*cos (2*x*cos θ)):=by
    have A:Continuous (fun θ:ℝ=>cos (2*x*cos θ)):=by fun_prop
    have B:Continuous (fun θ:ℝ=>cos (2*θ)*cos (2*x*cos θ)):=by fun_prop
    rw [←intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
      ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    change cos (2*x*cos θ)-cos (2*θ)*cos (2*x*cos θ)=2*(sin θ^2*cos (2*x*cos θ))
    rw [Real.cos_two_mul]
    linear_combination -2*cos (2*x*cos θ)*(sin_sq_add_cos_sq θ)
  norm_num only [Nat.reduceMul]
  linear_combination (1/π)*H

theorem even_zero_primitive(x r:ℝ):
    HasDerivAt (fun v:ℝ=>v^2*j1Scaled (x*v)) (2*r*bessel0 (x*r)) r:=by
  have D:HasDerivAt (fun v:ℝ=>j1Scaled (x*v)) (-(2*(x*r)*j2Scaled (x*r))*x) r:=by
    convert (j1_der (x*r)).comp r ((hasDerivAt_id' r).const_mul x) using 1 <;> first | rfl | ring
  convert ((hasDerivAt_id' r).pow 2).mul D using 1
  rw [bessel0_recurrence]
  change 2*r*(j1Scaled (x*r)-(x*r)^2*j2Scaled (x*r))=_
  dsimp
  ring

theorem K0_zero_exact(g t:ℝ):K0 g 0 t=j1Scaled (g*t)/2:=by
  unfold K0
  simp only [mul_zero,bessel0_zero,mul_one]
  have E:(fun r:ℝ=>r*bessel0 (g*r*t))=fun r=>r*bessel0 ((g*t)*r):=by
    funext r;rw [show g*r*t=g*t*r by ring]
  rw [E]
  have I:IntervalIntegrable (fun r:ℝ=>2*r*bessel0 ((g*t)*r)) volume 0 1:=
    ((continuous_const.mul continuous_id).mul (continuous_bessel0.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun r _=>even_zero_primitive (g*t) r) I
  have F:(fun r:ℝ=>2*r*bessel0 ((g*t)*r))=fun r=>2*(r*bessel0 ((g*t)*r)):=by funext r;ring
  rw [F,intervalIntegral.integral_const_mul] at H
  norm_num at H
  linarith

theorem thermal_z_le_one {t:ℝ}(T:0 < t):z t≤1:=by
  unfold z boseMoment
  rw [pow_one,div_le_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr T))]
  nlinarith [Real.add_one_le_exp t]

theorem evenForcing_norm_identity(g:ℝ):
    ‖evenForcing g‖^2=∫t in Ioi (0:ℝ),z t*j1Sq (g*t)/4:=by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  have E:(evenForcing g)=ᵐ[thermalMeasure] potential (evenKernel g):=
    BoundedContinuousFunction.coeFn_toLp _ _ _ _
  have H:(∫t,⟪(evenForcing g) t,(evenForcing g) t⟫_ℝ ∂thermalMeasure)=
      ∫t,j1Sq (g*t)/4 ∂thermalMeasure:=by
    apply integral_congr_ae
    filter_upwards [E] with t T
    rw [T,Real.inner_apply]
    change K0 g t 0*K0 g t 0=_
    rw [even_symm,K0_zero_exact]
    unfold j1Sq
    ring
  rw [H,thermal_measure_integral]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by ring

theorem evenForcing_strong_norm {g:ℝ}(G:0 < g):
    ‖evenForcing g‖^2≤2/(3*π*g):=by
  rw [evenForcing_norm_identity]
  have I:IntegrableOn (fun t:ℝ=>j1Sq (g*t)/4) (Ioi 0):=
    ((j1Sq_L1.comp_mul_left' G.ne').div_const 4).integrableOn
  have M:IntegrableOn (fun t:ℝ=>z t*j1Sq (g*t)/4) (Ioi 0):=by
    apply I.mono'
    · exact ((z_meas.mul (continuous_j1.pow 2 |>.comp
          (continuous_const.mul continuous_id)).measurable).div_const _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      have Z:=z_pos T
      have J:0≤j1Sq (g*t):=by unfold j1Sq;positivity
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (thermal_z_le_one T) J).trans_eq (one_mul _)) (by norm_num)
  calc
    _≤∫t in Ioi (0:ℝ),j1Sq (g*t)/4:=by
      apply integral_mono_ae M I
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      have J:0≤j1Sq (g*t):=by unfold j1Sq;positivity
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (thermal_z_le_one T) J).trans_eq (one_mul _)) (by norm_num)
    _=_:=by
      rw [integral_div,integral_comp_mul_left_Ioi j1Sq 0 G,mul_zero,smul_eq_mul,j1_half_period]
      field_simp [G.ne',Real.pi_ne_zero] <;> ring
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.K0_zero_exact
#print axioms AdS5CFT4.Perturbative.BES.Cusp.evenForcing_strong_norm
