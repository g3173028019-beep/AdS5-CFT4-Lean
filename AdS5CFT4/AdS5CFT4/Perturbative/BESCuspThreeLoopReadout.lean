import AdS5CFT4.Perturbative.BESCuspThreeLoopState
import Mathlib.NumberTheory.ZetaValues

/-! Actual third weak-coupling coefficient of the same all-g planar
BES cusp solution: f(g)=8g²−8π²g⁴/3+88π⁴g⁶/45+o(g⁶).
The physical equation and source scaling identification are inputs;
the coefficient follows from actual two nested dominated thermal
integrals, including doubled dressing and original zero edge. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

def outputJet(g t:ℝ):ℝ:=(Kfull g 0 t*physicalQuotient g t-1/4)/g^2

theorem outputJet_split(g t:ℝ):outputJet g t=edge g t*physicalQuotient g t+stateJet g t/2:=by
  unfold outputJet edge stateJet
  rw [output_edge]
  ring

theorem outputJet_limit(t:ℝ):Tendsto (fun g:ℝ=>outputJet g t) (𝓝[>] 0) (𝓝 (-t^2/4-moment 1/2)):=by
  simp_rw [outputJet_split]
  convert ((edge_limit t).mul (physical_state_weak t)).add ((actual_stateJet_limit t).div_const 2) using 1
  ring

theorem outputJet_bound {g:ℝ}(G:g≠0)(t:ℝ)(A:major g≤2)
    (H:contraction g (fullKernel g)<1/2)(G1:g^2≤1):
    |outputJet g t|≤(9/4)*t^2+(moment 2/2)*|t|+16*moment 1:=by
  rw [outputJet_split]
  have E:=abs_add_le (edge g t*physicalQuotient g t) (stateJet g t/2)
  rw [abs_mul,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at E
  have B:|physicalQuotient g t|≤4:=by
    simpa only [Real.norm_eq_abs] using ((physicalQuotient g).norm_coe_le_norm t).trans (actual_small_norm g A H)
  have J:=mul_le_mul (edge_bound G t) B (abs_nonneg _) (by positivity:t^2/2≥0)
  have K:=div_le_div_of_nonneg_right (stateJet_bound G t A H G1) (by norm_num:0≤(2:ℝ))
  linarith

def outputMajor(t:ℝ):ℝ:=(9/4)*boseMoment 3 t+(moment 2/2)*boseMoment 2 t+16*moment 1*z t
theorem outputMajor_L1:IntegrableOn outputMajor (Ioi 0):=
  (((bose_L1 3 (by decide)).const_mul (9/4)).add ((bose_L1 2 (by decide)).const_mul (moment 2/2))).add
    (z_L1.const_mul (16*moment 1))

theorem output_density_bound {g:ℝ}(G:g≠0){t:ℝ}(T:0<t)(A:major g≤2)
    (H:contraction g (fullKernel g)<1/2)(G1:g^2≤1):
    ‖z t*outputJet g t‖≤outputMajor t:=by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos T)]
  calc _≤z t*((9/4)*t^2+(moment 2/2)*|t|+16*moment 1):=
    mul_le_mul_of_nonneg_left (outputJet_bound G t A H G1) (z_pos T)
       _=_:=by unfold outputMajor;rw [abs_of_pos T,←thermal_power 2,←show z t*t=boseMoment 2 t from by simpa using thermal_power 1 t];ring

theorem output_integral_identity {g:ℝ}(G:g≠0):
    (∫t in Ioi (0:ℝ),z t*outputJet g t)=(actualField g 0-moment 1/4)/g^2:=by
  have E:(fun t:ℝ=>z t*outputJet g t)=fun t=>(1/g^2)*(z t*(Kfull g 0 t*physicalQuotient g t)-(1/4)*z t):=by
    funext t
    unfold outputJet
    ring
  have I:IntegrableOn (fun t:ℝ=>z t*(Kfull g 0 t*physicalQuotient g t)) (Ioi 0):=apply_L1 (fullKernel g) (physicalQuotient g) 0
  rw [E,integral_const_mul,integral_sub I (z_L1.const_mul (1/4)),integral_const_mul,z_int]
  have F:actualField g 0=(∫t in Ioi (0:ℝ),z t*(Kfull g 0 t*physicalQuotient g t)):=rfl
  rw [F]
  ring

theorem outputJet_cont(g:ℝ):Continuous (outputJet g):=by
  have K:Continuous (fun t:ℝ=>K0 g t 0):=K0_left_cont g 0
  have Q:Continuous (fun t:ℝ=>physicalQuotient g t):=(physicalQuotient g).continuous
  have E:outputJet g=fun t=>(K0 g t 0*physicalQuotient g t-1/4)/g^2:=by
    funext t
    unfold outputJet
    rw [output_edge]
  rw [E]
  exact ((K.mul Q).sub continuous_const).div_const _

theorem output_density_meas(g:ℝ):
    AEStronglyMeasurable (fun t:ℝ=>z t*outputJet g t) (volume.restrict (Ioi 0)):=
  (z_meas.mul (outputJet_cont g).measurable).aestronglyMeasurable

theorem output_bound_event:∀ᶠ g:ℝ in 𝓝[>] 0,
    ∀ᵐ t:ℝ ∂volume.restrict (Ioi 0),‖z t*outputJet g t‖≤outputMajor t:=by
  filter_upwards [weakCap_event,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with g H G
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact output_density_bound (ne_of_gt G) T H.1 H.2.1 H.2.2

theorem output_density_limit(t:ℝ):Tendsto (fun g:ℝ=>z t*outputJet g t) (𝓝[>] 0)
    (𝓝 (z t*(-t^2/4-moment 1/2))):=(outputJet_limit t).const_mul _

theorem output_dct:
    Tendsto (fun g:ℝ=>∫t in Ioi (0:ℝ),z t*outputJet g t) (𝓝[>] 0)
      (𝓝 (∫t in Ioi (0:ℝ),z t*(-t^2/4-moment 1/2))):=by
  exact tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=fun g t=>z t*outputJet g t)
    (f:=fun t:ℝ=>z t*(-t^2/4-moment 1/2)) (bound:=outputMajor)
    (Eventually.of_forall output_density_meas) output_bound_event outputMajor_L1
    (ae_of_all _ output_density_limit)

theorem output_thermal_limit:
    Tendsto (fun g:ℝ=>(actualField g 0-moment 1/4)/g^2) (𝓝[>] 0)
      (𝓝 (-moment 3/4-(moment 1)^2/2)):=by
  have E:(∫t in Ioi (0:ℝ),z t*(-t^2/4-moment 1/2))=-moment 3/4-(moment 1)^2/2:=by
    rw [show (fun t:ℝ=>z t*(-t^2/4-moment 1/2))=fun t=>(-1/4)*boseMoment 3 t-(moment 1/2)*z t by
      funext t;rw [←thermal_power 2];ring,
      integral_sub ((bose_L1 3 (by decide)).const_mul (-1/4)) (z_L1.const_mul (moment 1/2)),
      integral_const_mul,integral_const_mul,bose_eval 3 (by decide),z_int]
    unfold moment
    ring
  rw [←E]
  apply output_dct.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with g G
  exact output_integral_identity (ne_of_gt G)

theorem third_moment_eval:moment 3=π^4/15:=by
  have E:HasSum (zTerm 4) (π^4/90):=by
    have Z:zTerm 4=(fun n:ℕ=>((↑n+1:ℝ)^4)⁻¹):=by funext n;unfold zTerm;rw [one_div]
    rw [Z]
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have Z: zeta 4=π^4/90:=(zetaSum (s:=4) (by decide)).unique E
  unfold moment
  norm_num [Z]
  ring

theorem first_moment_eval:moment 1=π^2/6:=by
  have E:HasSum (zTerm 2) (π^2/6):=by
    have Z:zTerm 2=(fun n:ℕ=>((↑n+1:ℝ)^2)⁻¹):=by funext n;unfold zTerm;rw [one_div]
    rw [Z]
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have J:moment 1=zeta 2:=by unfold moment;norm_num
  rw [J];exact (zetaSum (s:=2) (by decide)).unique E

theorem actual_three_loop_cusp:
    Tendsto (fun g:ℝ=>(cusp g-(8*g^2-(8*π^2/3)*g^4))/g^6) (𝓝[>] 0) (𝓝 ((88/45)*π^4)):=by
  have J:=output_thermal_limit.const_mul (-64)
  rw [first_moment_eval,third_moment_eval,show -64*(-(π^4/15)/4-(π^2/6)^2/2)=(88/45)*π^4 by ring] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with g G
  have P:g≠0:=ne_of_gt G
  have E:=physicalQuotient_spec g 0
  rw [Kfull_zero_zero] at E
  unfold cusp actualField at *
  rw [E]
  field_simp [P] <;>ring

#print axioms output_thermal_limit
#print axioms actual_three_loop_cusp
end AdS5CFT4.Perturbative.BES.Cusp
