import AdS5CFT4.Gauge.MagneticPhotonFiniteRegular
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Actual subtraction of log(H/r) with physical horizon-scale
renormalization. The first-order momentum coefficient vanishes
in this scheme, established by actual two-parameter dominated
convergence, not by postulating the Ohmic constitutive law. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticPhoton
open Complex Real MeasureTheory Filter Set Metric
open BulkSound (S extn ext_val ext_cont)
open scoped Topology

def subFlux(z:Par)(x:ℝ):ℂ:=flux z x+(z.1^2+z.2)*A z 0*(Real.log x:ℂ)
def finFlux(z:Par)(x:ℝ):ℂ:=z.1+z.1*(∫t in x..1,remW z t)+z.2*(∫t in x..1,remA z t)
def renormalized(z:Par):ℂ:=finFlux z 0

theorem split_flux {z:Par}(G:good z)(hl:‖z.1‖≤1)(hp:‖z.2‖≤1)(hs:‖slope z‖≤1)
    {x:ℝ}(xp:0<x)(x1:x≤1):
    subFlux z x=finFlux z x:=by
  let iv:=fun t:ℝ=>((t⁻¹:ℝ):ℂ)
  have I:IntervalIntegrable iv volume x 1:=by
    apply ContinuousOn.intervalIntegrable;intro t ht;rw [uIcc_of_le x1] at ht
    exact continuous_ofReal.continuousAt.comp (continuousAt_inv₀ (xp.trans_le ht.1).ne') |>.continuousWithinAt
  have W:IntervalIntegrable (remW z) volume x 1:=
    (remW_int G hl hp hs).mono_set (by rw [uIcc_of_le x1,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left xp.le)
  have A1:IntervalIntegrable (remA z) volume x 1:=
    (remA_int z).mono_set (by rw [uIcc_of_le x1,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left xp.le)
  have R:(∫t in x..1,g z t)=z.1*(∫t in x..1,remW z t)+z.2*(∫t in x..1,remA z t)+
      (z.1^2+z.2)*A z 0*(∫t in x..1,iv t):=by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add (W.const_mul _) (A1.const_mul _),
      ←intervalIntegral.integral_add ((W.const_mul _).add (A1.const_mul _)) (I.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t ht
    unfold g remW remA iv
    push_cast;ring
  have L:(∫t in x..1,iv t) = -(Real.log x:ℂ):=by
    unfold iv
    rw [intervalIntegral.integral_ofReal,integral_inv_of_pos xp zero_lt_one,one_div,Real.log_inv,ofReal_neg]
  unfold subFlux flux finFlux
  rw [R,L]
  ring

theorem tail0_limit {F:ℝ→ℂ}(I:IntervalIntegrable F volume 0 1):
    Tendsto (fun x=>∫t in x..1,F t) (𝓝[>] 0) (𝓝 (∫t in (0:ℝ)..1,F t)):=by
  have C:=intervalIntegral.continuousOn_primitive_interval' I
     (show (1:ℝ)∈uIcc 0 1 from right_mem_uIcc)
  have H:ContinuousOn (fun x:ℝ=>∫t in x..1,F t) (uIcc 0 1):=by
    have E:(fun x:ℝ=>∫t in x..1,F t)=(fun x:ℝ=> -(∫t in (1:ℝ)..x,F t)):=by
      funext x
      exact intervalIntegral.integral_symm (f:=F) (μ:=volume) 1 x
    rw [E]
    exact C.neg
  have S:𝓝[>] (0:ℝ)≤𝓝[uIcc 0 1] 0:=by
    apply nhdsWithin_le_of_mem
    rw [uIcc_of_le zero_le_one]
    exact Filter.mem_of_superset (Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioc_subset_Icc_self
  exact (H 0 left_mem_uIcc).mono_left S

theorem actual_renormalized_UV {z:Par}(G:good z)(hl:‖z.1‖≤1)(hp:‖z.2‖≤1)(hs:‖slope z‖≤1):
    Tendsto (subFlux z) (𝓝[>] 0) (𝓝 (renormalized z)):=by
  have C:Tendsto (fun _:ℝ=>z.1) (𝓝[>] 0) (𝓝 z.1):=tendsto_const_nhds
  have D:Tendsto (finFlux z) (𝓝[>] 0) (𝓝 (renormalized z)):=
    (C.add ((tail0_limit (remW_int G hl hp hs)).const_mul z.1)).add
      ((tail0_limit (remA_int z)).const_mul z.2)
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x xp xt
  exact (split_flux G hl hp hs xp xt.le).symm

theorem smallParams:∀ᶠ z:Par in 𝓝 (0,0),good z ∧ ‖z.1‖≤1 ∧ ‖z.2‖≤1 ∧ ‖slope z‖≤1:=by
  have O:∀ᶠ z:Par in 𝓝 (0,0),‖z‖<1:=continuous_norm.continuousAt.tendsto.eventually
    (Iio_mem_nhds (by norm_num:‖((0,0):Par)‖<1))
  filter_upwards [actual_source_near,O] with z h hz
  exact ⟨h.1, (norm_fst_le z).trans hz.le,(norm_snd_le z).trans hz.le,h.2.2⟩

theorem actual_remainder_limits:
    Tendsto (fun z:Par=>∫t in (0:ℝ)..1,remW z t) (𝓝 (0,0)) (𝓝 0) ∧
    Tendsto (fun z:Par=>∫t in (0:ℝ)..1,remA z t) (𝓝 (0,0)) (𝓝 0):=by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  have J:∀ᵐ t ∂μ,Tendsto (fun z:Par=>remW z t) (𝓝 (0,0)) (𝓝 0):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have W:=((ContinuousMap.evalCLM ℂ (ShearVolterra.clip t):S→L[ℂ]ℂ).continuous.continuousAt.comp
      (slope_smooth good_zero).continuousAt).tendsto
    have W0:Tendsto (fun z:Par=>extn (slope z) t) (𝓝 (0,0)) (𝓝 0):=by simpa [extn,slope_zero,Function.comp_def] using W
    have P:ContinuousAt (fun z:Par=>z.1*source z) (0,0):=continuous_fst.continuousAt.mul (source_smooth good_zero).continuousAt
    have P0:Tendsto (fun z:Par=>z.1*A z 0) (𝓝 (0,0)) (𝓝 0):=by simpa [A0_source] using P.tendsto
    simpa [remW] using ((W0.sub P0).div_const (t:ℂ))
  have K:∀ᵐ t ∂μ,Tendsto (fun z:Par=>remA z t) (𝓝 (0,0)) (𝓝 0):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have C:Tendsto (fun z:Par=>‖slope z‖) (𝓝 (0,0)) (𝓝 0):=by simpa [slope_zero] using ((slope_smooth good_zero).continuousAt.norm).tendsto
    apply squeeze_zero_norm' _ C
    exact Eventually.of_forall (fun z=>by rw [remA_actual];exact avg_bound _ ht.1)
  constructor
  · have E:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) major
      (Eventually.of_forall (fun z=>(remW_meas z).aestronglyMeasurable))
      (smallParams.mono fun z hz=>(ae_restrict_mem measurableSet_Ioc).mono
        fun t ht=>remW_bound hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 ht)
      major_int.1 J
    simpa [intervalIntegral.integral_of_le zero_le_one,μ] using E
  · have E:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun _=>1)
      (Eventually.of_forall (fun z=>by rw [show remA z=avg (slope z) from funext (remA_actual z)];exact (avg_meas _).aestronglyMeasurable))
      (smallParams.mono fun z hz=>(ae_restrict_mem measurableSet_Ioc).mono
        fun t ht=>by rw [remA_actual];exact (avg_bound _ ht.1).trans hz.2.2.2)
      (integrableOn_const measure_Ioc_lt_top.ne) K
    simpa [intervalIntegral.integral_of_le zero_le_one,μ] using E

#print axioms actual_renormalized_UV
#print axioms actual_remainder_limits
end AdS5CFT4.Gauge.MagneticPhoton
