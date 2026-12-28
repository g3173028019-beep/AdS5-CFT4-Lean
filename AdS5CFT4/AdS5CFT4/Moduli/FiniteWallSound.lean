import AdS5CFT4.Moduli.FiniteWallThermality
/-! The actual isentropic homogeneous equilibrium pressure/energy
derivative along the neutral black-brane family at fixed wall. No
assertion that this thermodynamic derivative by itself computes a
front velocity or the complete finite-cutoff metric Green function. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteWall
open Black Real

theorem pressure_horizon_jet {H r:ℝ}(Hp:0<H)(hr:H<r)(L G:ℝ):
    HasDerivAt (fun h=>pressure L G (wcut h r))
      ((-2*H^3/(r^4*wcut H r))*(1-2/(wcut H r)^2)/(8*π*G*L)) H:=by
  have wp:=wcut_pos Hp hr
  have J:=wall_redshift_jet Hp hr
  have P:=((J.fun_add (((hasDerivAt_const H (2:ℝ)).fun_div J wp.ne'))).sub_const 3).div_const (8*π*G*L)
  convert P using 1
  · rfl
  · field_simp [wp.ne'] <;>ring

def slope(L G H r:ℝ):ℝ:=
    deriv (fun h=>pressure L G (wcut h r)) H/
    deriv (fun h=>energy L G (wcut h r)) H

theorem actual_thermodynamic_slope {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    slope L G H r=(2/(wcut H r)^2-1)/3:=by
  unfold slope
  rw [(pressure_horizon_jet Hp hr L G).deriv,(energy_horizon_jet Hp hr L G).deriv]
  have wp:=wcut_pos Hp hr
  field_simp [Lp.ne',Gp.ne',Hp.ne',(Hp.trans hr).ne',wp.ne',Real.pi_ne_zero] <;>ring

theorem cutoff_w_sq {H r:ℝ}(Hp:0<H)(hr:H<r):(wcut H r)^2=1-(H/r)^4:=
  Real.sq_sqrt (Real.sqrt_pos.mp (wcut_pos Hp hr)).le

theorem slope_ratio {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    slope L G H r=(1+(H/r)^4)/(3*(1-(H/r)^4)):=by
  rw [actual_thermodynamic_slope Lp Hp Gp hr,cutoff_w_sq Hp hr]
  have q:0<1-(H/r)^4:=Real.sqrt_pos.mp (wcut_pos Hp hr)
  set b : ℝ := (H/r)^4
  field_simp [q.ne'] <;>ring

theorem slope_exceeds_light_readout {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    1<slope L G H r ↔ (1:ℝ)/2<(H/r)^4:=by
  rw [slope_ratio Lp Hp Gp hr]
  have q:0<1-(H/r)^4:=Real.sqrt_pos.mp (wcut_pos Hp hr)
  rw [lt_div_iff₀ (by positivity : 0<3*(1-(H/r)^4))]
  constructor <;> intro hh <;>linarith

theorem slope_above_conformal {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    (1:ℝ)/3<slope L G H r:=by
  rw [slope_ratio Lp Hp Gp hr]
  have q:0<1-(H/r)^4:=Real.sqrt_pos.mp (wcut_pos Hp hr)
  rw [div_lt_div_iff₀ (by norm_num:0<(3:ℝ)) (by positivity:0<3*(1-(H/r)^4))]
  have p:0<(H/r)^4:=by have:=Hp.trans hr;positivity
  linarith

#print axioms pressure_horizon_jet
#print axioms actual_thermodynamic_slope
#print axioms slope_exceeds_light_readout
end AdS5CFT4.Moduli.FiniteWall
