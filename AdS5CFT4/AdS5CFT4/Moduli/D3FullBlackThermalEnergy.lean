import AdS5CFT4.Moduli.D3FullBlackChargeFirstLaw
import AdS5CFT4.Moduli.D3FullBlackThroatLimit
/-! The independently subtracted full D3 Hamiltonian subtracts
the RR/BPS ground-state energy, not an arbitrary constant.
The genuine near-extremal thermal energy per T⁴ approaches
the independently normalized black AdS5 CFT value. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter
open scoped Topology
def thermalEnergy(G L k:ℝ):ℝ:=fixedEnergy G L k-fluxCharge G L
theorem thermal_TS_ratio {G L k:ℝ}(Gp:0<G)(lp:0<L)(kp:0<k):
    thermalEnergy G L k/(fixedT L k*entropy G L k)=5/4-1/(1+sqrt (1+k)):=by
  unfold thermalEnergy
  rw [fixedE_formula lp kp,flux_charge_formula lp,actual_TS Gp lp kp,fixedh_pow lp kp]
  unfold fixedC
  have s:0<sqrt (1+k):=by positivity
  field_simp [Gp.ne',lp.ne',kp.ne',pi_pos.ne',s.ne',show 1+sqrt (1+k)≠0 by positivity]
  linear_combination -64*(sq_sqrt (show 0≤1+k by positivity))
theorem true_thermal_ratio_limit {G L:ℝ}(Gp:0<G)(lp:0<L):
    Tendsto (fun k=>thermalEnergy G L k/(fixedT L k*entropy G L k)) (𝓝[>] 0) (𝓝 (3/4)):=by
  have d:ContinuousAt (fun k:ℝ=>5/4-1/(1+sqrt (1+k))) 0:=by
    fun_prop (disch:=norm_num)
  have l:=d.continuousWithinAt (s:=Set.Ioi 0)
  have e:5/4-1/(1+sqrt (1+(0:ℝ)))=3/4:=by norm_num
  change Tendsto _ _ (𝓝 (5/4-1/(1+sqrt (1+(0:ℝ))))) at l
  rw [e] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with k kp
  exact (thermal_TS_ratio Gp lp kp).symm
theorem actual_thermal_T4_limit {gs α G L r:ℝ}(gp:0<gs)(ap:0<α)(Gp:0<G)(lp:0<L)(rp:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G=(2*π)^7*gs^2*α^4):
    Tendsto (fun k=>thermalEnergy G L k/(fixedT L k)^4) (𝓝[>] 0)
      (𝓝 (3*π^2*(N:ℝ)^2/8)):=by
  have t:=(true_thermal_ratio_limit Gp lp).mul
    (true_throat_entropy_ratio_limit gp ap Gp lp rp N flux iib)
  rw [show (3/4:ℝ)*(π^2/2*(N:ℝ)^2)=3*π^2*(N:ℝ)^2/8 by ring] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with k kp
  have tp:=fixedT_pos lp kp
  have sp:0<entropy G L k:=by unfold entropy;positivity [fixedArea_pos lp kp,pi_pos]
  change thermalEnergy G L k/(fixedT L k*entropy G L k)*
    (entropy G L k/(fixedT L k)^3)=_
  field_simp [tp.ne',sp.ne'] <;>ring
#print axioms thermal_TS_ratio
#print axioms actual_thermal_T4_limit
end AdS5CFT4.Moduli.FullBlackD3
