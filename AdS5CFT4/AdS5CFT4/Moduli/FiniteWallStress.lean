import AdS5CFT4.Moduli.D3BlackStress
/-! Finite timelike planar wall in the actual black D3 throat.
Here the Brown–York tensor is measured in the proper induced wall
metric, before the previously proved boundary conformal rescaling. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteWall
open Black Real
open scoped BigOperators

def shape (L H r:ℝ)(i:Bx):ℝ:=Bcurv L H r i i/inducedB L H r i i
def localStress (L H G r:ℝ)(i j:Bx):ℝ:=
  (-Bcurv L H r i j+(Btrace L H r-3/L)*inducedB L H r i j)/(8*π*G)
def mixedStress (L H G r:ℝ)(i:Bx):ℝ:=localStress L H G r i i/inducedB L H r i i
def energy (L G u:ℝ):ℝ:=3*(1-u)/(8*π*G*L)
def pressure (L G u:ℝ):ℝ:=(u+2/u-3)/(8*π*G*L)

theorem proper_shape {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r):
    shape L H r .t=(2-wcut H r^2)/(L*wcut H r) ∧
    ∀i:Fin 3,shape L H r (.y i)=wcut H r/L:=by
  have rp:=Hp.trans hr
  have wp:=wcut_pos Hp hr
  obtain ⟨_,hf,hs,hd⟩:=black_cutoff_jet Lp Hp hr
  constructor
  · unfold shape
    rw [Bcurv_components Lp rp,inducedB_components]
    rw [hs,hf,hd]
    field_simp [Lp.ne',rp.ne',wp.ne'] <;>ring
  · intro i
    unfold shape
    rw [Bcurv_components Lp rp,inducedB_components]
    simp only [ite_true]
    rw [hs,hf]
    field_simp [Lp.ne',rp.ne',wp.ne'] <;>ring

theorem proper_trace {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r):
    Btrace L H r=(2-wcut H r^2)/(L*wcut H r)+3*wcut H r/L:=by
  obtain ⟨ht,hx⟩:=proper_shape Lp Hp hr
  unfold Btrace sum4
  change shape L H r .t+∑i:Fin 3,shape L H r (.y i)=_
  simp_rw [ht,hx]
  simp
  ring

theorem actual_wall_stress {L H G r:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(hr:H<r):
    mixedStress L H G r .t= -energy L G (wcut H r) ∧
    ∀i:Fin 3,mixedStress L H G r (.y i)=pressure L G (wcut H r):=by
  have rp:=Hp.trans hr
  have wp:=wcut_pos Hp hr
  obtain ⟨_,hf,hs,hd⟩:=black_cutoff_jet Lp Hp hr
  have tr:=proper_trace Lp Hp hr
  constructor
  · unfold mixedStress localStress energy
    rw [Bcurv_components Lp rp,inducedB_components,tr]
    rw [hs,hf,hd]
    field_simp [Lp.ne',Gp.ne',rp.ne',wp.ne',Real.pi_ne_zero] <;>ring
  · intro i
    unfold mixedStress localStress pressure
    rw [Bcurv_components Lp rp,inducedB_components,tr]
    simp only [ite_true]
    rw [hs,hf]
    field_simp [Lp.ne',Gp.ne',rp.ne',wp.ne',Real.pi_ne_zero] <;>ring

#print axioms proper_shape
#print axioms actual_wall_stress
end AdS5CFT4.Moduli.FiniteWall
