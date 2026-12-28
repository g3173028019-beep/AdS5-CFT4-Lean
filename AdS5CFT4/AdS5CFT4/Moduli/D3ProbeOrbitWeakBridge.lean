import AdS5CFT4.Moduli.D3ProbeOrbitScatterBridge
import AdS5CFT4.Moduli.D3ProbeOrbitBorn
/-! Same independent strong DBI angle and weak local quartic impulse
coefficient in an ordered large impact then low speed limit. The weak
local velocity coefficient uses the SYM supersymmetric derivative
tensor/analytic continuation input; the selected Euclidean magnetic
and mixed-root one-loop coefficients are independently verified
elsewhere. Not full relativistic quantum W scattering. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real Filter Set
open scoped Topology Interval

def impactStrength(L e:ℝ):ℝ:=criticalFourth L e/4
def kappaAtImpact(L e b:ℝ):ℝ:=impactStrength L e/b^4

theorem impact_strength_pos {L e:ℝ}(Lp:0<L)(ep:0<e):0 < impactStrength L e:=by
  unfold impactStrength criticalFourth
  positivity

theorem physical_impact_parameter {L e j:ℝ}(ep:0<e):
    impactRatio L e j=kappaAtImpact L e (impact e j):=by
  unfold impactRatio kappaAtImpact impactStrength criticalFourth radialA radialC
  by_cases h:impact e j=0
  · simp [h]
  · field_simp [ep.ne',show e+2≠0 by positivity,h] <;>ring

theorem kappa_at_infinity {L e:ℝ}(Lp:0<L)(ep:0<e):
    Tendsto (kappaAtImpact L e) atTop (𝓝[>] 0):=by
  have h:Tendsto (fun b:ℝ=>b⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have H: Tendsto (kappaAtImpact L e) atTop (𝓝 0):=by
    change Tendsto (fun b:ℝ=>impactStrength L e/b^4) atTop (𝓝 0)
    simpa [div_eq_mul_inv,inv_pow] using (h.pow 4).const_mul (impactStrength L e)
  rw [nhdsWithin]
  apply tendsto_inf.2
  refine ⟨H,?_⟩
  rw [tendsto_principal]
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b bp
  exact div_pos (impact_strength_pos Lp ep) (pow_pos bp 4)

/-- This is an absolute coefficient of the actual angle, not just a
dimensionless statement about an arbitrarily chosen elliptic modulus. -/
theorem large_impact_angle {L e:ℝ}(Lp:0<L)(ep:0<e):
    Tendsto (fun b=>b^4*deflection (orbitDelta (kappaAtImpact L e b))) atTop
      (𝓝 (3*Real.pi/4*impactStrength L e)):=by
  have H:=((deflection_normalized_physical.comp (kappa_at_infinity Lp ep)).mul_const (impactStrength L e))
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b bp
  simp only [Function.comp_apply]
  unfold kappaAtImpact
  field_simp [bp.ne',(impact_strength_pos Lp ep).ne'] <;>ring

def flatEnergy(v:ℝ):ℝ:=(sqrt (1-v^2))⁻¹-1
def strongImpactCoefficient(L v:ℝ):ℝ:=3*Real.pi/4*impactStrength L (flatEnergy v)

theorem flat_energy_pos {v:ℝ}(vp:0<v)(v1:v<1):0<flatEnergy v:=by
  have p:0<1-v^2:=by nlinarith
  have q:sqrt (1-v^2)<1:=by
    calc
      sqrt (1-v^2)<sqrt 1:=sqrt_lt_sqrt p.le (by nlinarith [sq_pos_of_pos vp])
      _=1:=sqrt_one
  unfold flatEnergy
  apply sub_pos.mpr
  rw [←one_div]
  exact (lt_div_iff₀ (sqrt_pos.mpr p)).mpr (by simpa using q)

theorem slow_strong_coefficient {L:ℝ}(Lp:0<L):
    Tendsto (fun v=>strongImpactCoefficient L v/v^2) (𝓝[>] (0:ℝ))
      (𝓝 (3*Real.pi*L^4/16)):=by
  have H:=(threshold_ratio_limit Lp).const_mul (3*Real.pi*L^4/16)
  have H':Tendsto (fun v=>(3*Real.pi*L^4/16)*(criticalFourth L (flatEnergy v)/(L^4*v^2)))
      (𝓝[>] (0:ℝ)) (𝓝 (3*Real.pi*L^4/16)):=by simpa [flatEnergy] using H
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with v (vp:0<v)
  unfold strongImpactCoefficient impactStrength
  field_simp [vp.ne',Lp.ne'] <;>ring

theorem weak_same_scaled_coefficient {T v b L:ℝ}(Tp:0<T)(vp:0<v)(bp:0<b):
    Tendsto (fun R=> (b^4/v^2)*(-(∫t in -R..R,transverseForce (T*L^4/8) v b t)/(T*v))) atTop
      (𝓝 (3*Real.pi*L^4/16)):=by
  have H:=(born_deflection_coefficient (L:=L) Tp vp bp).const_mul (b^4/v^2)
  convert H using 1
  field_simp [vp.ne',bp.ne'] <;>ring
#print axioms physical_impact_parameter
#print axioms large_impact_angle
#print axioms slow_strong_coefficient
#print axioms weak_same_scaled_coefficient
end AdS5CFT4.Moduli.ProbeOrbit
