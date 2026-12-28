import AdS5CFT4.Perturbative.BESCuspAllCouplingHilbert
import AdS5CFT4.Perturbative.BESDressingStrong
/-! # Original BES fluctuation density and its regular zero endpoint.
Under the physical BES high-spin equation, the positive-temperature
measure formulation solved for the bounded quotient by z(t). Restore
the actual density σ(t)=z(t)b(t), including the regular right limit at
0 and the original L¹ convolution in the unweighted measure. The
scaling-function identification 16g²σ(0) is the literature input,
not a proof of the full duality or the nonperturbative field theory. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false
def physicalQuotient(g:ℝ):B:=Classical.choose (actual_finite_g_BES g).exists
theorem physicalQuotient_spec(g:ℝ)(t:ℝ):
    physicalQuotient g t=Kfull g t 0-4*g^2*thermalApply (fullKernel g) (physicalQuotient g) t:=
  Classical.choose_spec (actual_finite_g_BES g).exists t
def density(g t:ℝ):ℝ:=z t*physicalQuotient g t
def cusp(g:ℝ):ℝ:=16*g^2*physicalQuotient g 0
theorem true_density_L1(g:ℝ):IntegrableOn (density g) (Ioi (0:ℝ)):=by
  apply thermal_L1 (physicalQuotient g).continuous.measurable ‖physicalQuotient g‖
  intro t
  simpa only [Real.norm_eq_abs] using (physicalQuotient g).norm_coe_le_norm t
theorem true_density_source(g t:ℝ):
    density g t=z t*(Kfull g t 0-4*g^2*(∫s in Ioi (0:ℝ),Kfull g t s*density g s)):=by
  unfold density
  rw [physicalQuotient_spec g t]
  unfold thermalApply
  congr 3
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  change z s*(Kfull g t s*physicalQuotient g s)=Kfull g t s*(z s*physicalQuotient g s)
  ring
theorem actual_density_at_zero(g:ℝ):
    Tendsto (density g) (𝓝[>] 0) (𝓝 (physicalQuotient g 0)):=by
  have A:Tendsto z (𝓝[>] 0) (𝓝 1):=thermal_near_zero
  have B:Tendsto (physicalQuotient g) (𝓝[>] 0) (𝓝 (physicalQuotient g 0)):=((physicalQuotient g).continuous.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun t=>z t*physicalQuotient g t) (𝓝[>] 0) (𝓝 (physicalQuotient g 0))
  simpa only [density,one_mul] using A.mul B
theorem actual_cusp_readout(g:ℝ):
    Tendsto (fun t=>16*g^2*density g t) (𝓝[>] 0) (𝓝 (cusp g)):=
  (actual_density_at_zero g).const_mul _
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.true_density_source
#print axioms AdS5CFT4.Perturbative.BES.Cusp.actual_cusp_readout
