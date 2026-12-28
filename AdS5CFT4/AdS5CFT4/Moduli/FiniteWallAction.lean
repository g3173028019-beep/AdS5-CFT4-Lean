import AdS5CFT4.Moduli.FiniteWallThermality
import AdS5CFT4.Moduli.SpatialCircleAction
/-! The independently integrated actual Euclidean EH + GH +
flat counterterm equals the proper local wall free energy.
Reuses the identical neutral Euclidean cigar curvature from
the double-Wick circle comparison, but changes the readout
from asymptotic coordinate volume to the physical finite wall. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteWall
open Black Real Matrix

def properVolume(L H r:ℝ):ℝ:=sqrt (SpatialCircle.inducedMetric L H r).det
def localActionDensity(L G H r:ℝ):ℝ:=SpatialCircle.regulatedAction L G H r/properVolume L H r

theorem actual_proper_volume {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r):
    properVolume L H r=(r/L)^4*wcut H r:=by
  unfold properVolume
  rw [SpatialCircle.induced_volume Lp Hp hr]
  change (r/L)^3*sqrt (lapse L H r)=_
  rw [(black_cutoff_jet Lp Hp hr).2.2.1]
  ring

theorem actual_action_density {L G H r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    localActionDensity L G H r= -pressure L G (wcut H r):=by
  have wp:=wcut_pos Hp hr
  have rp:=Hp.trans hr
  obtain ⟨h4,_,_,_⟩:=black_cutoff_jet Lp Hp hr
  unfold localActionDensity pressure
  rw [actual_proper_volume Lp Hp hr,SpatialCircle.actual_action_cutoff Lp Hp Gp hr,h4]
  field_simp [Lp.ne',Gp.ne',rp.ne',wp.ne',Real.pi_ne_zero,
    show 1+wcut H r≠0 by positivity] <;>ring

theorem actual_action_thermal {L G H r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    localActionDensity L G H r=energy L G (wcut H r)-localT L H r*localS L G H r:=by
  rw [actual_action_density Lp Hp Gp hr,←actual_gibbs_duhem Lp Hp Gp hr]
  ring

#print axioms actual_action_density
#print axioms actual_action_thermal
end AdS5CFT4.Moduli.FiniteWall
