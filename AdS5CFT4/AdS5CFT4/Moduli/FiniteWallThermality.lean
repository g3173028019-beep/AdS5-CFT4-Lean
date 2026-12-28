import AdS5CFT4.Moduli.FiniteWallStress
/-! Correct local (proper induced metric) Tolman temperature and
horizon entropy per unit proper spatial wall volume. True wall
first law at fixed r from differentiated Brown–York energy. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteWall
open Black Real Set Filter
open scoped Topology

def localT(L H r:ℝ):ℝ:=hawkingT L H/Real.sqrt (lapse L H r)
def localS(L G H r:ℝ):ℝ:=horizonEntropy L H G/(r/L)^3

theorem actual_local_T {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r):
    localT L H r=H/(π*L*r*wcut H r):=by
  obtain ⟨_,_,hs,_⟩:=black_cutoff_jet Lp Hp hr
  have wp:=wcut_pos Hp hr
  unfold localT hawkingT
  rw [hs]
  field_simp [Lp.ne',(Hp.trans hr).ne',wp.ne',Real.pi_ne_zero] <;>ring

theorem actual_local_S {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r)(G:ℝ):
    localS L G H r=H^3/(4*G*r^3):=by
  unfold localS
  rw [horizon_entropy_exact Lp Hp]
  field_simp [Lp.ne',(Hp.trans hr).ne'] <;>ring

theorem actual_gibbs_duhem {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    energy L G (wcut H r)+pressure L G (wcut H r)=localT L H r*localS L G H r:=by
  obtain ⟨h4,_,_,_⟩:=black_cutoff_jet Lp Hp hr
  have wp:=wcut_pos Hp hr
  rw [actual_local_T Lp Hp hr,actual_local_S Lp Hp hr]
  unfold energy pressure
  field_simp [Lp.ne',Gp.ne',(Hp.trans hr).ne',wp.ne',Real.pi_ne_zero]
  linear_combination -8*h4

theorem wall_redshift_jet {H r:ℝ}(Hp:0<H)(hr:H<r):
    HasDerivAt (fun h=>wcut h r) (-2*H^3/(r^4*wcut H r)) H:=by
  have rp:=Hp.trans hr
  have wp:=wcut_pos Hp hr
  have H1:HasDerivAt (fun h:ℝ=>1-(h/r)^4) (-4*(H/r)^3/r) H:=by
    convert (((((hasDerivAt_id' H).div_const r).pow 4).neg).const_add 1) using 1
    norm_num <;>ring
  have hh:1-(H/r)^4≠0:=ne_of_gt (Real.sqrt_pos.mp wp)
  convert H1.sqrt hh using 1
  · rfl
  · change -2*H^3/(r^4*wcut H r)=(-4*(H/r)^3/r)/(2*wcut H r)
    field_simp [rp.ne',wp.ne'] <;>ring

theorem energy_horizon_jet {H r:ℝ}(Hp:0<H)(hr:H<r)(L G:ℝ):
    HasDerivAt (fun h=>energy L G (wcut h r)) (6*H^3/(r^4*wcut H r*(8*π*G*L))) H:=by
  have H1:=(((wall_redshift_jet Hp hr).neg.const_add 1).const_mul 3).div_const (8*π*G*L)
  convert H1 using 1
  · funext h;unfold energy;simp [Pi.neg_apply];ring
  · ring

theorem entropy_horizon_jet {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    HasDerivAt (fun h=>localS L G h r) (3*H^2/(4*G*r^3)) H:=by
  have J:HasDerivAt (fun h:ℝ=>h^3/(4*G*r^3)) (3*H^2/(4*G*r^3)) H:=by
    convert (((hasDerivAt_id' H).pow 3).div_const (4*G*r^3)) using 1 <;>norm_num
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds Hp hr] with h hh
  exact actual_local_S Lp hh.1 hh.2 G

theorem actual_first_law {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    deriv (fun h=>energy L G (wcut h r)) H=
    localT L H r*deriv (fun h=>localS L G h r) H:=by
  rw [(energy_horizon_jet Hp hr L G).deriv,(entropy_horizon_jet Lp Hp Gp hr).deriv,
    actual_local_T Lp Hp hr]
  field_simp [Lp.ne',Gp.ne',(Hp.trans hr).ne',(wcut_pos Hp hr).ne',Real.pi_ne_zero]
  ring

#print axioms actual_gibbs_duhem
#print axioms actual_first_law
end AdS5CFT4.Moduli.FiniteWall
