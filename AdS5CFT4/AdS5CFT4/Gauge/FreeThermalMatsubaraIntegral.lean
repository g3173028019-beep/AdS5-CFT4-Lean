import AdS5CFT4.Gauge.FreeThermalMatsubara
import AdS5CFT4.Gauge.FreeThermalBallistic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Exact integrated vacuum-subtracted thermal free connected shear
susceptibility. The pair Lehmann transform uses 2Ω/(Ω²+ν_n²);
the independently derived diagonal Gibbs susceptibility contributes
only at Matsubara n=0. The high-Matsubara limit and static value follow
from actual integrability of the finite-color pair continuum. No
relaxation peak is used in this Euclidean susceptibility statement. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeThermal
open Real Filter Set MeasureTheory Moduli.Black.Gas
open scoped Topology
def matsWeight (Q Ω:ℝ):ℝ:=Ω^2/(Ω^2+Q^2)
def pairSusceptibility (d T Q:ℝ):ℝ:=
  (2/π)*∫Ω in Ioi (0:ℝ),continuumExcess d T Ω/Ω*matsWeight Q Ω
def freeConnected (d T Q:ℝ):ℝ:=pairSusceptibility d T Q+(if Q=0 then ballisticSusceptibility d T else 0)
theorem matsWeight_range (Q Ω:ℝ):0≤matsWeight Q Ω ∧ matsWeight Q Ω≤1:=by
  unfold matsWeight
  constructor
  · positivity
  · by_cases z:Ω^2+Q^2=0
    · simp [z]
    · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm z))).mpr (by linarith [sq_nonneg Q])
theorem matsWeight_limit (Ω:ℝ):Tendsto (fun Q=>matsWeight Q Ω) atTop (𝓝 0):=by
  have A:Tendsto (fun Q:ℝ=>Ω^2/Q^2) atTop (𝓝 0):=by
    have t:=tendsto_inv_atTop_zero (𝕜:=ℝ);have s:=(t.pow 2).const_mul (Ω^2);norm_num at s
    apply s.congr;intro Q;rw [div_eq_mul_inv]
  apply squeeze_zero' _ _ A
  · exact Eventually.of_forall fun Q=>(matsWeight_range Q Ω).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with Q q
    unfold matsWeight;exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos q) (by linarith [sq_nonneg Ω])
theorem pair_susceptibility_static {T:ℝ} (h:0<T) (d:ℝ):
    pairSusceptibility d T 0=freeEnergyDensity d T/30:=by
  unfold pairSusceptibility
  have E:(∫Ω in Ioi (0:ℝ),continuumExcess d T Ω/Ω*matsWeight 0 Ω)=∫Ω in Ioi (0:ℝ),continuumExcess d T Ω/Ω:=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro Ω p
    change continuumExcess d T Ω/Ω*(Ω^2/(Ω^2+0^2))=continuumExcess d T Ω/Ω
    rw [zero_pow (by decide:2≠0),add_zero,div_self (pow_ne_zero 2 (show 0<Ω from p).ne'),mul_one]
  rw [E,continuum_moment h]
theorem pair_susceptibility_high {T:ℝ} (h:0<T) (d:ℝ):
    Tendsto (pairSusceptibility d T) atTop (𝓝 0):=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  let f:=fun Ω=>continuumExcess d T Ω/Ω
  have i:Integrable f μ:=continuum_integrable h d
  have M:∀ᶠ Q:ℝ in atTop,AEStronglyMeasurable (fun Ω=>f Ω*matsWeight Q Ω) μ:=by
    filter_upwards with Q
    have m:Measurable (matsWeight Q):=by unfold matsWeight;fun_prop
    exact i.aestronglyMeasurable.mul m.aestronglyMeasurable
  have B:∀ᶠ Q:ℝ in atTop,∀ᵐΩ ∂μ,‖f Ω*matsWeight Q Ω‖≤‖f Ω‖:=by
    filter_upwards with Q;filter_upwards with Ω
    rw [norm_mul,Real.norm_eq_abs (matsWeight Q Ω),abs_of_nonneg (matsWeight_range Q Ω).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (matsWeight_range Q Ω).2
  have V:∀ᵐΩ ∂μ,Tendsto (fun Q=>f Ω*matsWeight Q Ω) atTop (𝓝 (0:ℝ)):=by
    filter_upwards with Ω;simpa only [mul_zero] using (matsWeight_limit Ω).const_mul (f Ω)
  have A:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun Ω=>‖f Ω‖) M B i.norm V
  simp only [integral_zero] at A
  unfold pairSusceptibility
  simpa only [mul_zero] using A.const_mul (2/π)
theorem free_connected_static {T:ℝ} (h:0<T) (d:ℝ):
    freeConnected d T 0=3*freeEnergyDensity d T/10:=by
  unfold freeConnected;rw [if_pos rfl,pair_susceptibility_static h,ballistic_four_fifteenths h]
  ring
theorem free_connected_high {T:ℝ} (h:0<T) (d:ℝ):Tendsto (freeConnected d T) atTop (𝓝 0):=by
  apply (pair_susceptibility_high h d).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Q q
  unfold freeConnected;rw [if_neg q.ne',add_zero]
theorem free_static_high_gap {T:ℝ} (h:0<T) (d:ℝ):
    Tendsto (fun Q=>freeConnected d T 0-freeConnected d T Q) atTop (𝓝 (3*freeEnergyDensity d T/10)):=by
  have A:=(free_connected_high h d).const_sub (freeConnected d T 0)
  simpa only [sub_zero,free_connected_static h d] using A
#print axioms free_static_high_gap
end AdS5CFT4.Gauge.FreeThermal

