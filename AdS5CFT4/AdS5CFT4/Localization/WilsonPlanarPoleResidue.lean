import AdS5CFT4.Localization.WilsonComplexBesselDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Actual first planar logarithmic-response pole and nonzero
residue, not just a real zero of the numerator's model series. -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

def z0:ℂ:=((-firstRoot:ℝ):ℂ)

theorem planar_first_residue:
    Tendsto (fun z:ℂ=>(z-z0)*planarResponse z) (𝓝[≠] z0) (𝓝 (z0/(2*(Real.pi:ℂ)^2))) :=by
  have S:cShift 2 z0≠0:=by
    rw [←(cBessel_deriv z0).deriv]
    exact planar_boundary_simple
  have D:Tendsto (fun z:ℂ=>cBessel z/(z-z0)) (𝓝[≠] z0) (𝓝 (cShift 2 z0)):=by
    have H:=(cBessel_deriv z0).tendsto_slope
    have E:cBessel z0=0:=planar_boundary_zero
    change Tendsto (fun z:ℂ=>slope cBessel z0 z) (𝓝[≠] z0) (𝓝 (cShift 2 z0)) at H
    simpa only [slope_def_field,E,sub_zero] using H
  have C:Tendsto (cShift 2) (𝓝[≠] z0) (𝓝 (cShift 2 z0)):=
    (cShift_deriv 2 z0).continuousAt.continuousWithinAt
  have A:Tendsto (fun z:ℂ=>z/(2*(Real.pi:ℂ)^2)) (𝓝[≠] z0) (𝓝 (z0/(2*(Real.pi:ℂ)^2))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).div_const _
  have H:=A.mul (C.div D S)
  rw [div_self S,mul_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,D.eventually_ne S] with z Z F
  have NZ:z-z0≠0:=sub_ne_zero.mpr Z
  have B:cBessel z≠0:=by
    intro E
    apply F
    simp [E]
  change z/(2*(Real.pi:ℂ)^2)*(cShift 2 z/(cBessel z/(z-z0)))=(z-z0)*planarResponse z
  unfold planarResponse
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [NZ,B,P] <;> ring

theorem planar_residue_nonzero:z0/(2*(Real.pi:ℂ)^2)≠0:=by
  have Z:z0≠0:=by unfold z0;exact_mod_cast (neg_ne_zero.mpr first_root_spec.1.ne')
  exact div_ne_zero Z (mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)))

#print axioms planar_first_residue
#print axioms planar_residue_nonzero
end AdS5CFT4.Localization.WilsonZeros
