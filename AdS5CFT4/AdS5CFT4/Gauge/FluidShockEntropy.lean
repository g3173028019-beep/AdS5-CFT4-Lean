import AdS5CFT4.Gauge.FluidShockConservation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Absolute conformal thermal readout and endpoint entropy
condition. p=c T⁴, s=4c T³ and η=s/(4π); the latter is the
previous independently checked classical black-D3 Kubo result.
The pressure coefficient c>0 can be kept arbitrary or set to
strong planar N=4 c=π²N²/8. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidShock
open Real Set
def temperature(c F G v:ℝ):ℝ:=(pOf F G v/c)^(1/4:ℝ)
def entropy(c F G v:ℝ):ℝ:=4*c*temperature c F G v^3
def viscosity(c F G v:ℝ):ℝ:=entropy c F G v/(4*π)
def entropyFlux(c F G v:ℝ):ℝ:=entropy c F G v*wOf v
theorem temperature_pos {c F G v:ℝ}(hc:0<c)(hp:0<pOf F G v):0<temperature c F G v:=by
  unfold temperature;positivity
theorem actual_temperature {c F G v:ℝ}(hc:0<c)(hp:0<pOf F G v):
    temperature c F G v^4=pOf F G v/c:=by
  unfold temperature
  rw [←rpow_mul_natCast (by positivity : 0≤pOf F G v/c)]
  norm_num
theorem actual_thermal_norm {c F G v:ℝ}(hc:0<c)(hp:0<pOf F G v):
    temperature c F G v*entropy c F G v=4*pOf F G v ∧
      0<entropy c F G v ∧ 0<viscosity c F G v ∧ viscosity c F G v/entropy c F G v=1/(4*π):=by
  have P:=temperature_pos hc hp
  have E:=actual_temperature hc hp
  refine ⟨?_,?_,?_,?_⟩
  · unfold entropy
    rw [show temperature c F G v*(4*c*temperature c F G v^3)=4*c*temperature c F G v^4 by ring,E]
    field_simp [hc.ne']
  · unfold entropy;positivity
  · unfold viscosity entropy;positivity [pi_pos]
  · unfold viscosity
    field_simp [show entropy c F G v≠0 by unfold entropy;positivity,pi_ne_zero]
theorem entropy_power {c F G v:ℝ}(hc:0<c)(hp:0<pOf F G v):
    entropy c F G v^4=256*c*(pOf F G v)^3:=by
  unfold entropy
  rw [show (4*c*temperature c F G v^3)^4=256*c^4*(temperature c F G v^4)^3 by ring,
    actual_temperature hc hp]
  field_simp [hc.ne'] <;>ring
theorem endpoint_flux_power {c F G v:ℝ}(hc:0<c)(hv:0<v)(hv1:v<1)(hp:0<pOf F G v)
    (H:pOf F G v=F*(1-v^2)/(4*v)):
    entropyFlux c F G v^4=4*c*F^3*v*(1-v^2):=by
  unfold entropyFlux
  rw [mul_pow,entropy_power hc hp,H]
  unfold wOf
  rw [div_pow,div_pow,show b v^4=(b v^2)^2 by ring,bsq hv hv1]
  field_simp [hv.ne',(sqrt_pos.mp (bpos hv hv1)).ne'] <;>ring
theorem true_entropy_jump {c F a b:ℝ}(hc:0<c)(hF:0<F)(ha:0<a)(hlt:a<b)(hb:b<1)(hab:a*b=1/3):
    entropyFlux c F (F*momentumRatio a b) a^4-
      entropyFlux c F (F*momentumRatio a b) b^4=4*c*F^3*(b-a)^3 ∧
      entropyFlux c F (F*momentumRatio a b) b < entropyFlux c F (F*momentumRatio a b) a:=by
  have pa:=positive_pressure ha hb hF (show a∈Icc a b from ⟨le_rfl,hlt.le⟩) hab
  have pb:=positive_pressure ha hb hF (show b∈Icc a b from ⟨hlt.le,le_rfl⟩) hab
  have Q:=actual_endpoint_pressure (F:=F) ha (ha.trans hlt) hab
  have E:entropyFlux c F (F*momentumRatio a b) a^4-
      entropyFlux c F (F*momentumRatio a b) b^4=4*c*F^3*(b-a)^3:=by
    rw [endpoint_flux_power hc ha (hlt.trans hb) pa Q.1,endpoint_flux_power hc (ha.trans hlt) hb pb Q.2]
    linear_combination 12*c*F^3*(b-a)*hab
  refine ⟨E,?_⟩
  have P:0<4*c*F^3*(b-a)^3:=by positivity
  have A:0<entropyFlux c F (F*momentumRatio a b) a:=by
    unfold entropyFlux
    exact mul_pos (actual_thermal_norm hc pa).2.1 (wOf_pos ha (hlt.trans hb))
  have B:0<entropyFlux c F (F*momentumRatio a b) b:=by
    unfold entropyFlux
    exact mul_pos (actual_thermal_norm hc pb).2.1 (wOf_pos (ha.trans hlt) hb)
  by_contra! H
  have N:=pow_le_pow_left₀ A.le H 4
  linarith
#print axioms actual_thermal_norm
#print axioms endpoint_flux_power
#print axioms true_entropy_jump
end AdS5CFT4.Gauge.FluidShock
