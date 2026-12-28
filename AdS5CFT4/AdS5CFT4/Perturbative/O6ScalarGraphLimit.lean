import AdS5CFT4.Perturbative.O6ScalarK0Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Actual strong O(6) two-scalar graph logarithmic coefficient,
with uniform global rapidity domination. Unlike a pointwise
expansion under an unbounded integral, the independent positive
spectral weight is genuinely integrable. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Strong
open Real MeasureTheory Set Filter
open scoped Topology
open AdS5CFT4.Moduli.BFMixed

def normalizedDensity(s θ:ℝ):ℝ:=
  spectralWeight θ*K0 (2*exp (-s)*cosh (θ/2))/s

theorem normalizedDensity_cont(s:ℝ):Continuous (normalizedDensity s):=
  (scalarGraph_density_cont (exp (-s)) (exp_pos _)).div_const s

theorem normalizedDensity_pointwise(θ:ℝ):
    Tendsto (fun s:ℝ=>normalizedDensity s θ) atTop (𝓝 (spectralWeight θ)):=by
  have H:=scaled_K0_log_limit (2*cosh (θ/2)) (by positivity)
  have K:=H.const_mul (spectralWeight θ)
  have E(s:ℝ):spectralWeight θ*(K0 ((2*cosh (θ/2))*exp (-s))/s)=normalizedDensity s θ:=by
    unfold normalizedDensity
    rw [show (2*cosh (θ/2))*exp (-s)=2*exp (-s)*cosh (θ/2) by ring]
    ring
  simpa only [E,mul_one] using K

theorem normalizedDensity_uniform:
    ∀ᶠ s:ℝ in atTop,∀ θ,‖normalizedDensity s θ‖≤2*spectralWeight θ:=by
  have H:=scaled_K0_log_limit 2 (by norm_num)
  have E:∀ᶠ s:ℝ in atTop,K0 (2*exp (-s))/s<2:=
    H (Iio_mem_nhds (by norm_num : (1:ℝ)<2))
  filter_upwards [E,eventually_gt_atTop (0:ℝ)] with s hs hpos
  intro θ
  have P:0<2*exp (-s):=by positivity
  have Q:0<2*exp (-s)*cosh (θ/2):=by positivity
  have A:0≤K0 (2*exp (-s)*cosh (θ/2)):=(positive_K0 Q).le
  rw [normalizedDensity,Real.norm_of_nonneg (div_nonneg (mul_nonneg (spectralWeight_nonneg _) A) hpos.le),
    mul_div_assoc]
  have B:K0 (2*exp (-s)*cosh (θ/2))≤K0 (2*exp (-s)):=
    K0_antitone_pos P (le_mul_of_one_le_right P.le (one_le_cosh _))
  calc
    _≤spectralWeight θ*(K0 (2*exp (-s))/s):=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right B hpos.le) (spectralWeight_nonneg _)
    _≤spectralWeight θ*2:=mul_le_mul_of_nonneg_left hs.le (spectralWeight_nonneg _)
    _=_:=by ring

theorem scalarGraph_exp_log_limit:
    Tendsto (fun s:ℝ=>scalarGraph (exp (-s))/s) atTop (𝓝 spectralMass):=by
  have H:=tendsto_integral_filter_of_dominated_convergence
    (F:=normalizedDensity) (f:=spectralWeight) (bound:=fun θ=>2*spectralWeight θ)
    (Eventually.of_forall fun s=>(normalizedDensity_cont s).aestronglyMeasurable)
    (normalizedDensity_uniform.mono fun s hs=>ae_of_all _ hs)
    (spectralWeight_L1.const_mul 2)
    (ae_of_all _ normalizedDensity_pointwise)
  have E(s:ℝ):(∫θ:ℝ,normalizedDensity s θ)=scalarGraph (exp (-s))/s:=by
    unfold normalizedDensity scalarGraph
    rw [integral_div]
  simpa only [E,spectralMass] using H

theorem actual_scalarGraph_log_limit:
    Tendsto (fun z:ℝ=>scalarGraph z/(-log z)) (𝓝[>] (0:ℝ)) (𝓝 spectralMass):=by
  have L:Tendsto (fun z:ℝ=>-log z) (𝓝[>] (0:ℝ)) atTop:=
    tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero
  have H:=scalarGraph_exp_log_limit.comp L
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0<z at hz
  change scalarGraph (exp (-(-log z)))/(-log z)=_
  rw [neg_neg,exp_log hz]

theorem actual_log_coefficient_positive:0<spectralMass:=spectralMass_pos

#print axioms actual_scalarGraph_log_limit
#print axioms actual_log_coefficient_positive
end AdS5CFT4.Perturbative.O6Strong
