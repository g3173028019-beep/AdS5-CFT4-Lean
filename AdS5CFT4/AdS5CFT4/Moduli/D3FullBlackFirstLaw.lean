import AdS5CFT4.Moduli.D3FullBlackEnergyLimit
import AdS5CFT4.Moduli.D3FullBlackHeatCapacity
/-! Independent fixed-RR-charge first law on the original
classical asymptotically flat D3 solution. The asymptotic
Hamiltonian mass above was fixed by actual reference
subtraction, while the entropy and Hawking temperature
came from independent horizon geometry. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter
open scoped Topology
def fixedEnergy(G L k:ℝ):ℝ:=totalEnergy G (fixedC L k) ((fixedh L k)^4)
def energySlope(G L k:ℝ):ℝ:=π^2*L^4/(32*G)*(6+5*k)/((1+k)*sqrt (1+k))
theorem fixedE_formula {G L k:ℝ}(lp:0<L)(kp:0<k):
    fixedEnergy G L k=π^2*L^4/(16*G)*(5*k+4)/sqrt (1+k):=by
  unfold fixedEnergy totalEnergy
  rw [fixedh_pow lp kp]
  unfold fixedC
  ring
theorem actual_energy_jet {G L k:ℝ}(Gp:0<G)(lp:0<L)(kp:0<k):
    HasDerivAt (fixedEnergy G L) (energySlope G L k) k:=by
  have hp:0<1+k:=by positivity
  have q:=sqrt_pos.mpr hp
  have U:=(((hasDerivAt_id k).const_mul 5).add_const 4).const_mul (π^2*L^4/(16*G))
  have d:=((hasDerivAt_id k).const_add 1).sqrt hp.ne'
  have e:fixedEnergy G L=ᶠ[𝓝 k] (fun x=>π^2*L^4/(16*G)*(5*x+4)/sqrt (1+x)):=by
    filter_upwards [lt_mem_nhds kp] with x xp
    exact fixedE_formula lp xp
  apply ((U.div d q.ne').congr_of_eventuallyEq e).congr_deriv
  unfold energySlope
  simp only [id_eq]
  have S:=sq_sqrt hp.le
  field_simp [Gp.ne',hp.ne',q.ne']
  rw [S]
  ring
theorem area_log_slope {L k:ℝ}(lp:0<L)(kp:0<k):
    deriv (fixedArea L) k=fixedArea L k*(6+5*k)/(8*k*(1+k)):=by
  have ap:=fixedArea_pos lp kp
  have p:0<8*(fixedArea L k)^7:=by positivity
  have j:=((fixedArea_diff lp kp).hasDerivAt.pow 8).deriv
  have je:deriv (fun x=>(fixedArea L x)^8) k=8*(fixedArea L k)^7*deriv (fixedArea L) k:=by
    change deriv (fun x=>(fixedArea L x)^8) k=_ at j
    simpa using j
  apply mul_left_cancel₀ p.ne'
  calc _=slopeA8 L k:=by rw [←je,(actual_Apow_jet lp kp).deriv]
    _=(fixedArea L k)^8*(6+5*k)/(k*(1+k)):=by
      rw [fixed_A8_formula lp kp]
      unfold slopeA8 A8
      field_simp [kp.ne',show 1+k≠0 by positivity] <;>ring
    _=_:=by field_simp [kp.ne',show 1+k≠0 by positivity] <;>ring
theorem entropy_log_slope {G L k:ℝ}(lp:0<L)(kp:0<k):
    deriv (entropy G L) k=entropy G L k*(6+5*k)/(8*k*(1+k)):=by
  unfold entropy
  rw [((fixedArea_diff lp kp).hasDerivAt.const_mul (π^3/(4*G))).deriv,area_log_slope lp kp]
  ring
theorem actual_TS {G L k:ℝ}(Gp:0<G)(lp:0<L)(kp:0<k):
    fixedT L k*entropy G L k=π^2/(4*G)*(fixedh L k)^4:=by
  unfold fixedT entropy fixedArea hawkingT
  rw [actual_area_density (fixedC_pos lp kp) (fixedh_pos lp kp)]
  have wp:0<sqrt (H (fixedC L k) (fixedh L k)):=sqrt_pos.mpr (Hpos (fixedC_pos lp kp) (fixedh_pos lp kp))
  field_simp [Gp.ne',pi_pos.ne',(fixedh_pos lp kp).ne',wp.ne'] <;>ring
theorem true_fixed_charge_first_law {G L k:ℝ}(Gp:0<G)(lp:0<L)(kp:0<k):
    deriv (fixedEnergy G L) k=fixedT L k*deriv (entropy G L) k:=by
  rw [(actual_energy_jet Gp lp kp).deriv,entropy_log_slope lp kp]
  calc
    _=(π^2/(4*G)*(fixedh L k)^4)*(6+5*k)/(8*k*(1+k)):=by
      rw [fixedh_pow lp kp]
      unfold energySlope fixedC
      field_simp [Gp.ne',kp.ne',show 1+k≠0 by positivity,show sqrt (1+k)≠0 by positivity] <;>ring
    _=_:=by rw [←actual_TS Gp lp kp];ring
#print axioms actual_energy_jet
#print axioms actual_TS
#print axioms true_fixed_charge_first_law
end AdS5CFT4.Moduli.FullBlackD3
