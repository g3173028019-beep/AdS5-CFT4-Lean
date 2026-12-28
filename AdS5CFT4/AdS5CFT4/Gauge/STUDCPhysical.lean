import AdS5CFT4.Gauge.STUDCFlux
import AdS5CFT4.Moduli.STUBYCutoff
import AdS5CFT4.Moduli.STUBoundaryReadout
import AdS5CFT4.Moduli.D3Newton
/-! Actual unequal-three-charge STU normalization. The radial
Maxwell charge equals the independently measured thermodynamic/Gauss
charge. Boundary source a_i=A_i/L brings a second L to conductivity.
The regular EF horizon coefficient is determined by actual scalar
kinetic factors X_i^{-2} and spatial area, with no static 1/f factor. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open Real
open AdS5CFT4.Moduli.STU
open scoped BigOperators
def Kcan(G:ℝ):ℝ:=1/(16*π*G)
def gaugeWeight(Q:Charge)(r:ℝ)(i:Fin 3):ℝ:=exp (-2*lX Q i r)
theorem gaugeWeight_value {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    gaugeWeight Q r i=B Q r i^2/rootP Q r^4:=by
  unfold gaugeWeight
  rw [show -2*lX Q i r= -(lX Q i r+lX Q i r) by ring,exp_neg,exp_add,
    X_actual rp qp i]
  field_simp [(root_pos Q r).ne',(Bpos rp qp i).ne'] <;> ring
theorem spatial_root {Q:Charge}{L r:ℝ}(lp:0<L):
    sqrt (xEF Q L r)=rootP Q r/L:=by
  unfold xEF
  rw [←div_pow,Real.sqrt_sq (div_pos (root_pos Q r) lp).le]
theorem actual_can_charge {Q:Charge}{M L G r:ℝ}
    (lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    canCharge (Kcan G) (gaugeWeight Q r i) (cEF Q r) (xEF Q L r) (ED Q M L r i)=
      Kcan G*(2*sqrt (M*Q i)/L^4):=by
  unfold canCharge
  rw [spatial_root lp,gaugeWeight_value rp qp i]
  unfold cEF xEF ED w
  field_simp [lp.ne',rp.ne',(root_pos Q r).ne',(Bpos rp qp i).ne'] <;> ring
theorem actual_Gauss_match {Q:Charge}{L G h r:ℝ}(lp:0<L)(hp:0<h)(rp:0<r)(qp:∀i,0≤Q i)
    (i:Fin 3):
    L*canCharge (Kcan G) (gaugeWeight Q r i) (cEF Q r) (xEF Q L r) (ED Q (horizonM Q h) L r i)=
      boundaryDensity Q L G h i:=by
  rw [actual_can_charge lp rp qp i]
  unfold Kcan boundaryDensity
  rw [mul_assoc L (common L G) (stateCharge Q L h i),←true_Gauss_charge lp hp rp qp i]
  unfold canonicalDensity
  rw [physical_flux lp rp qp i]
  ring

def horizonConductance(Q:Charge)(L G h:ℝ)(i:Fin 3):ℝ:=
  L/(16*π*G)*B Q h i^2/rootP Q h^3
theorem actual_physical_horizon_conductance {Q:Charge}{L G h:ℝ}
    (lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    L^2*sigmaH (Kcan G) (gaugeWeight Q h i) (xEF Q L h)=horizonConductance Q L G h i:=by
  unfold sigmaH
  rw [spatial_root lp,gaugeWeight_value hp qp i]
  unfold Kcan horizonConductance
  field_simp [lp.ne',(root_pos Q h).ne'] <;> ring
theorem horizon_conductance_pos {Q:Charge}{L G h:ℝ}
    (lp:0<L)(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    0<horizonConductance Q L G h i:=by
  unfold horizonConductance
  positivity [Bpos hp qp i,root_pos Q h]

def physicalCurrent(Q:Charge)(L G h r:ℝ)(i:Fin 3)(s E Bd:ℝ):ℝ:=
  L*canCurrent (Kcan G) (gaugeWeight Q r i) (fEF Q (horizonM Q h) L r)
    (cEF Q r) (xEF Q L r) s (ED Q (horizonM Q h) L r i) (L*E) Bd

theorem actual_physical_horizon_Ohm {Q:Charge}{L G h:ℝ}
    (lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3)(s E Bd:ℝ):
    physicalCurrent Q L G h h i s E Bd=
      horizonConductance Q L G h i*E+boundaryDensity Q L G h i*(-s):=by
  unfold physicalCurrent
  have F:fEF Q (horizonM Q h) L h=0:=by unfold fEF;rw [horizon_zero hp,zero_div]
  rw [F,physical_horizon_current]
  have C:=actual_physical_horizon_conductance (G:=G) lp hp qp i
  have N:=actual_Gauss_match (G:=G) lp hp hp qp i
  rw [←C,←N]
  ring

theorem actual_STU_tree_horizon {Q:Charge}{gs α L G10 G h r:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)
    (ht:0<G10)(hG:0<G)(hp:0<h)(hr:0<r)(qp:∀i,0≤Q i)(N:ℕ)(i:Fin 3)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    horizonConductance Q L G h i=(N:ℝ)^2*B Q h i^2/(8*π^2*L^2*rootP Q h^3):=by
  have D:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha hl ht hG hr N flux iib red
  have E:L^3/(16*π*G)=(N:ℝ)^2/(8*π^2):=by
    calc
      _=(π*L^3/(8*G))/(2*π^2):=by field_simp [Real.pi_ne_zero,hG.ne'];ring
      _=_:=by rw [D];ring
  unfold horizonConductance
  calc
    _=(L^3/(16*π*G))*B Q h i^2/(L^2*rootP Q h^3):=by field_simp [hl.ne'] <;> ring
    _=_:=by rw [E];ring
#print axioms actual_Gauss_match
#print axioms actual_physical_horizon_Ohm
#print axioms actual_STU_tree_horizon
end AdS5CFT4.Gauge.STUDC
