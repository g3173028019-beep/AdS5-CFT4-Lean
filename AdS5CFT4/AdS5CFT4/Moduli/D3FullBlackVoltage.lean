import AdS5CFT4.Moduli.D3FullBlackFirstLaw
import AdS5CFT4.Moduli.D3ProbeQuartic
/-! Physical RR chemical potential difference and flux charge
in the original full D3 geometry. The potential at infinity
and on the horizon are both taken from the actual electric
five-form primitive verified independently. The charge uses
the measured canonical F5 in the same orientation, and its
energy normalization agrees with the independently supplied
BPS D3 brane tension after flux quantization. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter VolumeWarp
open scoped Topology
def electricPrimitive(L C r:ℝ):ℝ:=L^4/C*(H C r)⁻¹
def voltage(L C h:ℝ):ℝ:=L^4/C-electricPrimitive L C h
def fixedVoltage(L k:ℝ):ℝ:=voltage L (fixedC L k) (fixedh L k)
def fluxCharge(G L:ℝ):ℝ:=measuredFlux L 0/(16*π*G)
theorem actual_potential_limit(L C:ℝ):
    Tendsto (electricPrimitive L C) atTop (𝓝 (L^4/C)):=by
  have h:Tendsto (H C) atTop (𝓝 1):=by
    unfold H
    simpa using tendsto_const_nhds.add (inverse_four_limit C)
  have v:=h.inv₀ (show (1:ℝ)≠0 by norm_num)
  unfold electricPrimitive
  simpa using v.const_mul (L^4/C)
theorem actual_voltage {L C h:ℝ}(Cp:0<C)(hp:0<h):
    voltage L C h=L^4/(C+h^4):=by
  unfold voltage electricPrimitive H
  field_simp [Cp.ne',hp.ne',show C+h^4≠0 by positivity] <;>ring
theorem fixed_voltage_formula {L k:ℝ}(lp:0<L)(kp:0<k):
    fixedVoltage L k=1/sqrt (1+k):=by
  unfold fixedVoltage
  rw [actual_voltage (fixedC_pos lp kp) (fixedh_pos lp kp),fixedh_pow lp kp,
    show fixedC L k+k*fixedC L k=(1+k)*fixedC L k by ring]
  unfold fixedC
  have s:0<sqrt (1+k):=by positivity
  field_simp [lp.ne',s.ne',show 1+k≠0 by positivity]
  rw [sq_sqrt (by positivity:0≤1+k)]
theorem flux_charge_formula {G L:ℝ}(lp:0<L):
    fluxCharge G L=π^2*L^4/(4*G):=by
  unfold fluxCharge
  rw [fixed_measured_flux lp]
  field_simp [pi_pos.ne'] <;>ring
theorem actual_flux_charge_Ljet {G L:ℝ}(lp:0<L):
    HasDerivAt (fluxCharge G) (π^2*L^3/G) L:=by
  have e:fluxCharge G=ᶠ[𝓝 L] (fun x=>π^2*x^4/(4*G)):=by
    filter_upwards [lt_mem_nhds lp] with x xp
    exact flux_charge_formula xp
  apply ((((hasDerivAt_pow 4 L).const_mul (π^2)).div_const (4*G)).congr_of_eventuallyEq e).congr_deriv
  ring
theorem physical_tension_charge {G L gs α r:ℝ}(Gp:0<G)(lp:0<L)(gp:0<gs)(ap:0<α)(rp:0<r)(N:ℕ)
    (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G=(2*π)^7*gs^2*α^4):
    fluxCharge G L=N*Probe4.tension3 gs α:=by
  rw [flux_charge_formula lp,(quantized_flux_iff_charge gp rp 1 (L^4) N).mp quantized]
  have gi:G=8*π^6*gs^2*α^4:=by
    apply mul_left_cancel₀ (show (16:ℝ)*π≠0 by positivity)
    linear_combination iib
  rw [gi]
  unfold Probe4.tension3
  field_simp [pi_pos.ne',gp.ne',ap.ne'] <;>ring
#print axioms actual_potential_limit
#print axioms fixed_voltage_formula
#print axioms actual_flux_charge_Ljet
#print axioms physical_tension_charge
end AdS5CFT4.Moduli.FullBlackD3
