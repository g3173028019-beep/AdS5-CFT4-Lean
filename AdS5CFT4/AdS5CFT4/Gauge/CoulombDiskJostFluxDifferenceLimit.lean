import AdS5CFT4.Gauge.CoulombDiskJostFluxDifference
import AdS5CFT4.Gauge.CoulombDiskInertiaDictionary
/-! The selected above-gap difference of genuinely normalized
original momenta has a finite real limit without evaluating the
common logarithmic UV counterterm. Compare the two identical-source
solutions in the same scheme. The physical outward response is
the previously independent microscopic Goldstone inertia. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Real Complex Filter Set
open AdS5CFT4.Moduli.RGWall.Disk.CB (k kpos)
open scoped Topology
theorem actual_flux_difference_limit {L a p:ℝ}(hl:0<L)(ha:0<a)(pp:0<p):
    Tendsto (fluxDifference L a (-1) p) (𝓝[>] (0:ℝ)) (𝓝 (-((k L a*a/L:ℝ):ℂ)))∧
    Tendsto (fluxDifference L a (-4) p) (𝓝[>] (0:ℝ)) (𝓝 (-((2*k L a*a/L:ℝ):ℂ))):=by
  let κ:=k L a
  have D:=actual_physical_uv_derivative hl ha pp
  have Q:=actual_unit_source hl ha pp 2 (Or.inl rfl)
  have S:ContinuousAt (fun z:ℝ=>(Real.sinh (κ*z):ℂ)) 0:=by fun_prop
  have C:ContinuousAt (fun z:ℝ=>(Real.cosh (κ*z):ℂ)) 0:=by fun_prop
  have S0:=S.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
  have C0:=C.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
  simp only [mul_zero,Real.cosh_zero,Complex.ofReal_one,Real.sinh_zero,Complex.ofReal_zero] at C0 S0
  have F:=S0.div (C0.mul (C0.add_const 1)) (by norm_num:((1:ℂ)*(1+1))≠0)
  have G:=S0.div C0 (by norm_num:((1:ℂ))≠0)
  have P:Tendsto (fun _ : ℝ=>(κ:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (κ:ℂ)):=tendsto_const_nhds
  have R:= P.div C0 (by norm_num:((1:ℂ))≠0)
  have U:=((F.mul D).sub (R.mul Q)).const_mul (a/L:ℂ)
  have V:=((G.mul D).sub (Q.const_mul (2*(κ:ℂ)))).const_mul (a/L:ℂ)
  simp only [zero_div,zero_mul,div_one,mul_one,zero_sub] at U V
  have E: (a/L:ℂ)*(-↑κ) = -((k L a*a/L:ℝ):ℂ):=by dsimp [κ];push_cast;ring
  have H: (a/L:ℂ)*(-(2*(κ:ℂ))) = -((2*k L a*a/L:ℝ):ℂ):=by dsimp [κ];push_cast;ring
  rw [E] at U
  rw [H] at V
  constructor
  · apply U.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (a/L:ℂ)*(
      ((Real.sinh (k L a*z):ℂ)/((Real.cosh (k L a*z):ℂ)*((Real.cosh (k L a*z):ℂ)+1)))*deriv (normalizedMode L a 2 p) z-
      (k L a:ℂ)/(Real.cosh (k L a*z):ℂ)*normalizedMode L a 2 p z)=_
    exact (actual_flux_difference_shapes hl ha hz pp).1.symm
  · apply V.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (a/L:ℂ)*((Real.sinh (k L a*z):ℂ)/(Real.cosh (k L a*z):ℂ)*deriv (normalizedMode L a 2 p) z-
      2*(k L a:ℂ)*normalizedMode L a 2 p z)=_
    exact (actual_flux_difference_shapes hl ha hz pp).2.symm
theorem actual_canonical_response_difference {L a p:ℝ}(hl:0<L)(ha:0<a)(pp:0<p)(G:ℝ):
    Tendsto (fun z=> -((Protected.KK.RVector.inverseCoupling L G/L:ℝ):ℂ)*fluxDifference L a (-1) p z)
        (𝓝[>] (0:ℝ)) (𝓝 (CoulombDiskInertia.mixedMagnitude L a G:ℂ))∧
    Tendsto (fun z=> -((Protected.KK.RVector.inverseCoupling L G/L:ℝ):ℂ)*fluxDifference L a (-4) p z)
        (𝓝[>] (0:ℝ)) (𝓝 ((2*CoulombDiskInertia.mixedMagnitude L a G:ℝ):ℂ)):=by
  obtain ⟨A,B⟩:=actual_flux_difference_limit hl ha pp
  constructor
  · have C:=A.const_mul (-((Protected.KK.RVector.inverseCoupling L G/L:ℝ):ℂ))
    convert C using 1
    unfold CoulombDiskInertia.mixedMagnitude
    push_cast;ring
  · have C:=B.const_mul (-((Protected.KK.RVector.inverseCoupling L G/L:ℝ):ℂ))
    convert C using 1
    unfold CoulombDiskInertia.mixedMagnitude
    push_cast;ring
#print axioms actual_flux_difference_limit
#print axioms actual_canonical_response_difference
end AdS5CFT4.Gauge.CoulombDiskJost
