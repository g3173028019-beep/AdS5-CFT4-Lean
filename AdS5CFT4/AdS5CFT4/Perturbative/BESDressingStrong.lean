import AdS5CFT4.Perturbative.BESBesselRecurrence
import AdS5CFT4.Perturbative.BESDressingWeak
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! # Same selected physical BES coefficient at large positive coupling.
After actual change-of-variable u=g*t, the thermal factor is
(u/g)/(exp(u/g)−1), in [0,1] and tending to 1. The preceding exact
ordinary-Bessel period and a global integrable bound give the
classical leading c₂₃(g)/g→1; no assumption of a uniform expansion
or all-charge AFS/BES identification. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
theorem thermal_factor_bound {t:ℝ} (T:0<t):0≤boseMoment 1 t ∧ boseMoment 1 t≤1:=by
  constructor
  · exact bose_nonneg 1 T
  · unfold boseMoment;rw [pow_one,div_le_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr T))]
    linarith [Real.add_one_le_exp t]
theorem thermal_near_zero:Tendsto (boseMoment 1) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have H:= (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have E:Tendsto (fun t:ℝ=>t⁻¹*(exp t-1)) (𝓝[>] 0) (𝓝 1):=by simpa only [zero_add,exp_zero,smul_eq_mul] using H
  have B:boseMoment 1=(fun t:ℝ=>t/(exp t-1)):=by funext t;unfold boseMoment;rw [pow_one]
  rw [B]
  simpa only [mul_inv_rev,inv_inv,div_eq_mul_inv,inv_one,mul_comm] using E.inv₀ (by norm_num)
def strongDensity (g x:ℝ):ℝ:=classicalDensity x*boseMoment 1 (x/g)
theorem strongDensity_meas (g:ℝ):Measurable (strongDensity g):=by
  have H:Measurable (fun x:ℝ=>boseMoment 1 (x/g)):=by unfold boseMoment;fun_prop
  exact classicalDensity_cont.measurable.mul H
theorem strongDensity_limit (x:ℝ) (X:0<x):
    Tendsto (fun g:ℝ=>strongDensity g x) atTop (𝓝 (classicalDensity x)):=by
  have E:Tendsto (fun g:ℝ=>x/g) atTop (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul x
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
      exact div_pos X G
  simpa only [strongDensity,mul_one,Function.comp_def] using (thermal_near_zero.comp E).const_mul (classicalDensity x)
theorem strongIntegral_limit:Tendsto (fun g:ℝ=>∫x in Ioi (0:ℝ),strongDensity g x) atTop (𝓝 (1/4)):=by
  rw [←classical_period]
  refine tendsto_integral_filter_of_dominated_convergence (fun x=>‖classicalDensity x‖)
    (Eventually.of_forall (fun g=>(strongDensity_meas g).aestronglyMeasurable)) ?_ classicalDensity_L1.norm ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    have F:=thermal_factor_bound (div_pos (show 0<x from X) G)
    unfold strongDensity;rw [norm_mul,Real.norm_eq_abs (boseMoment 1 (x/g)),abs_of_nonneg F.1]
    exact (mul_le_mul_of_nonneg_left F.2 (norm_nonneg _)).trans_eq (mul_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact strongDensity_limit x X
theorem actualC23_strong_change {g:ℝ} (G:0<g):
    actualC23 g/g=4*(∫x in Ioi (0:ℝ),strongDensity g x):=by
  unfold actualC23
  have E:(∫t in Ioi (0:ℝ),bessel1 (g*t)*bessel2 (g*t)/(t*(Real.exp t-1)))=
      ∫t in Ioi (0:ℝ),g^2*strongDensity g (g*t):=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro t T
    have P:0<t:=T
    have X:0<g*t:=mul_pos G P
    unfold strongDensity
    dsimp only
    rw [classicalDensity_original X.ne',show g*t/g=t by field_simp]
    unfold boseMoment;rw [pow_one]
    field_simp [G.ne',P.ne',(sub_pos.mpr (one_lt_exp_iff.mpr P)).ne'] <;>ring
  rw [E,integral_const_mul,integral_comp_mul_left_Ioi (strongDensity g) 0 G,mul_zero,smul_eq_mul]
  field_simp [G.ne'] <;>ring
theorem actualC23_strong:Tendsto (fun g:ℝ=>actualC23 g/g) atTop (𝓝 1):=by
  have E:Tendsto (fun g:ℝ=>4*(∫x in Ioi (0:ℝ),strongDensity g x)) atTop (𝓝 1):=by
    convert strongIntegral_limit.const_mul (4:ℝ) using 1 <;>ring
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  exact (actualC23_strong_change G).symm
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.actualC23_strong
