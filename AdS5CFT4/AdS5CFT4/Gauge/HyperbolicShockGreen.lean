import AdS5CFT4.SUSY.ShockGeodesicKernel
/-! General screen mass on unit H3, now set by the actual arbitrary
nonextreme hyperbolic black-hole horizon rather than the vacuum
Siklos operator with fixed m²=3. Reuse its measured H3 angular area. -/
noncomputable section
namespace AdS5CFT4.Gauge.HyperbolicShock
open AdS5CFT4.SUSY.ShockH3 Real Filter MeasureTheory Set
open scoped Topology Interval
def radialGreen(a ρ:ℝ):ℝ:=exp (-a*ρ)/(4*π*sinh ρ)
def radialFlux(a ρ:ℝ):ℝ:= -exp (-a*ρ)*(a*sinh ρ+cosh ρ)
def radialMass(a ρ:ℝ):ℝ:=(a^2-1)*exp (-a*ρ)*sinh ρ
theorem radial_green_jet(a:ℝ){ρ:ℝ}(hp:0<ρ):
    HasDerivAt (radialGreen a) (radialFlux a ρ/area ρ) ρ:=by
  have E:=((hasDerivAt_id' ρ).const_mul (-a)).exp
  have S:4*π*sinh ρ≠0:=by positivity
  convert E.div ((hasDerivAt_sinh ρ).const_mul (4*π)) S using 1
  · rfl
  · unfold radialFlux area
    field_simp [pi_ne_zero,(sinh_pos_iff.mpr hp).ne'] <;>ring
theorem radial_flux_jet(a ρ:ℝ):HasDerivAt (radialFlux a) (radialMass a ρ) ρ:=by
  have E:=((hasDerivAt_id' ρ).const_mul (-a)).exp
  convert E.neg.mul (((hasDerivAt_sinh ρ).const_mul a).add (hasDerivAt_cosh ρ)) using 1
  · rfl
  · unfold radialMass
    simp only [Pi.add_apply,Pi.neg_apply,id_eq]
    ring
theorem radial_equation(a:ℝ){ρ:ℝ}(hp:0<ρ):
    deriv (fun r=>area r*deriv (radialGreen a) r) ρ=
      (a^2-1)*area ρ*radialGreen a ρ:=by
  have E:(fun r=>area r*deriv (radialGreen a) r)=ᶠ[𝓝 ρ]radialFlux a:=by
    filter_upwards [Ioi_mem_nhds hp] with r hr
    rw [(radial_green_jet a hr).deriv]
    have H:area r≠0:=by unfold area;have H0:=sinh_pos_iff.mpr (show 0<r from hr);positivity
    field_simp
  rw [E.deriv_eq,(radial_flux_jet a ρ).deriv]
  unfold area radialMass radialGreen
  field_simp [pi_ne_zero,(sinh_pos_iff.mpr hp).ne'] <;>ring
theorem radial_unit_source(a:ℝ){R:ℝ}(f fp:ℝ→ℝ)(D:∀r,HasDerivAt f (fp r) r)
    (C:Continuous fp)(vanish:f R=0):
    (∫r in (0:ℝ)..R,radialFlux a r*fp r+radialMass a r*f r)=f 0:=by
  have d(r:ℝ):HasDerivAt (fun x=>radialFlux a x*f x)
      (radialFlux a r*fp r+radialMass a r*f r) r:=by
    convert (radial_flux_jet a r).mul (D r) using 1 <;>ring
  have Fc:Continuous f:=continuous_iff_continuousAt.mpr fun r=>(D r).continuousAt
  have Ac:Continuous (radialFlux a):=continuous_iff_continuousAt.mpr fun r=>(radial_flux_jet a r).continuousAt
  have Mc:Continuous (radialMass a):=by unfold radialMass;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>d r)
    (((Ac.mul C).add (Mc.mul Fc)).intervalIntegrable ..),vanish]
  norm_num [radialFlux]
theorem radial_decays {a:ℝ}(ha:0<a):Tendsto (radialGreen a) atTop (𝓝 0):=by
  have T:Tendsto (fun r:ℝ=>exp (-a*r)) atTop (𝓝 0):=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))
  apply squeeze_zero' (Filter.eventually_atTop.mpr ⟨1,fun r p=>by unfold radialGreen;positivity [sinh_pos_iff.mpr (show 0<r by linarith)]⟩) _
    (by simpa using T.div_const (4*π*sinh 1))
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with r p
  unfold radialGreen
  simpa only [neg_mul] using div_le_div_of_nonneg_left (exp_pos (-a*r)).le (show 0<4*π*sinh 1 by positivity)
    (mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr p) (show 0≤4*π by positivity))
theorem special_vacuum_green:radialGreen 2=AdS5CFT4.SUSY.ShockH3.green:=rfl
#print axioms radial_equation
#print axioms radial_unit_source
#print axioms radial_decays
end AdS5CFT4.Gauge.HyperbolicShock
