import AdS5CFT4.Moduli.D3FullBlackVoltage
/-! Classical continuous charge work term of the same original
black D3 family. Flux length L may vary continuously here; after
integer flux quantization the derivative is classical, not a
derivative along a literally continuous finite-N spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter
open scoped Topology
theorem energy_L_jet {G L k:ℝ}(Gp:0<G)(lp:0<L)(kp:0<k):
    HasDerivAt (fun l=>fixedEnergy G l k) (π^2*L^3/(4*G)*(5*k+4)/sqrt (1+k)) L:=by
  have e:(fun l=>fixedEnergy G l k)=ᶠ[𝓝 L]
      (fun l=>π^2*l^4/(16*G)*(5*k+4)/sqrt (1+k)):=by
    filter_upwards [lt_mem_nhds lp] with l hp
    exact fixedE_formula hp kp
  apply ((((((hasDerivAt_pow 4 L).const_mul (π^2)).div_const (16*G)).mul_const (5*k+4)).div_const
    (sqrt (1+k))).congr_of_eventuallyEq e).congr_deriv
  ring
theorem area8_L_jet {L k:ℝ}(lp:0<L)(kp:0<k):
    HasDerivAt (fun l=>(fixedArea l k)^8) (40*L^39*k^6/(1+k)) L:=by
  have e:(fun l=>(fixedArea l k)^8)=ᶠ[𝓝 L] (fun l=>l^40*k^6/(1+k)):=by
    filter_upwards [lt_mem_nhds lp] with l hp
    exact fixed_A8_formula hp kp
  apply ((((hasDerivAt_pow 40 L).mul_const (k^6)).div_const (1+k)).congr_of_eventuallyEq e).congr_deriv
  ring
theorem area_L_diff {L k:ℝ}(lp:0<L)(kp:0<k):DifferentiableAt ℝ (fun l=>fixedArea l k) L:=by
  have p:=pow_pos (fixedArea_pos lp kp) 8
  have d:=(((area8_L_jet lp kp).sqrt p.ne').sqrt (sqrt_pos.mpr p).ne').sqrt (sqrt_pos.mpr (sqrt_pos.mpr p)).ne'
  have F:(fun l=>fixedArea l k)=ᶠ[𝓝 L] (fun l=>sqrt (sqrt (sqrt ((fixedArea l k)^8)))):=by
    filter_upwards [lt_mem_nhds lp] with l hl
    rw [show (fixedArea l k)^8=(((fixedArea l k)^2)^2)^2 by ring,
      sqrt_sq (sq_nonneg _),sqrt_sq (sq_nonneg _),sqrt_sq (fixedArea_pos hl kp).le]
  exact (d.congr_of_eventuallyEq F).differentiableAt
theorem area_L_slope {L k:ℝ}(lp:0<L)(kp:0<k):
    deriv (fun l=>fixedArea l k) L=5*fixedArea L k/L:=by
  have p:0<8*(fixedArea L k)^7:=by positivity [fixedArea_pos lp kp]
  have d:=((area_L_diff lp kp).hasDerivAt.pow 8).deriv
  have D:deriv (fun l=>(fixedArea l k)^8) L=8*(fixedArea L k)^7*deriv (fun l=>fixedArea l k) L:=by
    change deriv (fun l=>(fixedArea l k)^8) L=_ at d
    simpa using d
  apply mul_left_cancel₀ p.ne'
  calc _=40*L^39*k^6/(1+k):=by rw [←D,(area8_L_jet lp kp).deriv]
    _=40*(fixedArea L k)^8/L:=by
      rw [fixed_A8_formula lp kp]
      unfold A8
      field_simp [lp.ne',show 1+k≠0 by positivity] <;>ring
    _=_:=by ring
theorem entropy_L_slope {G L k:ℝ}(lp:0<L)(kp:0<k):
    deriv (fun l=>entropy G l k) L=5*entropy G L k/L:=by
  unfold entropy
  rw [((area_L_diff lp kp).hasDerivAt.const_mul (π^3/(4*G))).deriv,area_L_slope lp kp]
  ring
theorem genuine_charge_work_first_law {G L k:ℝ}(Gp:0<G)(lp:0<L)(kp:0<k):
    deriv (fun l=>fixedEnergy G l k) L=
      fixedT L k*deriv (fun l=>entropy G l k) L+
      fixedVoltage L k*deriv (fluxCharge G) L:=by
  rw [(energy_L_jet Gp lp kp).deriv,entropy_L_slope lp kp,(actual_flux_charge_Ljet (G:=G) lp).deriv,
    fixed_voltage_formula lp kp]
  rw [show fixedT L k*(5*entropy G L k/L)=5/L*(fixedT L k*entropy G L k) by ring,
    actual_TS Gp lp kp,fixedh_pow lp kp]
  unfold fixedC
  field_simp [Gp.ne',lp.ne',show sqrt (1+k)≠0 by positivity] <;>ring
/-- Two independent tangents span the selected continuous (L,κ)
solution family: κ variation is fixed charge, L variation has
the genuine measured chemical work. -/
theorem both_first_law_rows {G L k:ℝ}(Gp:0<G)(lp:0<L)(kp:0<k):
    deriv (fixedEnergy G L) k=fixedT L k*deriv (entropy G L) k∧
    deriv (fun l=>fixedEnergy G l k) L=fixedT L k*deriv (fun l=>entropy G l k) L+
      fixedVoltage L k*deriv (fluxCharge G) L:=
  ⟨true_fixed_charge_first_law Gp lp kp,genuine_charge_work_first_law Gp lp kp⟩
#print axioms genuine_charge_work_first_law
#print axioms both_first_law_rows
end AdS5CFT4.Moduli.FullBlackD3
