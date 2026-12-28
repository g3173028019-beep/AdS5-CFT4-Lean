import AdS5CFT4.Moduli.STUBYGeometry
import AdS5CFT4.Moduli.STUHorizon
/-! Exact finite planar Brown–York cutoff readout in the conventional
finite scalar counterterm scheme. Every cutoff denominator is positive
in the true exterior; the divergent pieces cancel before the limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real
def Fbar(Q:Charge)(M r:ℝ):ℝ:=D Q M r/P Q r
def Xsum(Q:Charge)(r:ℝ):ℝ:=exp (lX Q 0 r)+exp (lX Q 1 r)+exp (lX Q 2 r)
theorem root_two(Q:Charge)(r:ℝ):rootP Q r^2=exp (log (P Q r)/3):=by unfold rootP;rw [←exp_nat_mul,Real.exp_eq_exp];norm_num <;>ring
theorem X_actual {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    exp (lX Q i r)=rootP Q r^2/B Q r i:=by
  unfold lX;rw [exp_sub,exp_log (Bpos rp qp i),root_two]
theorem Xsum_actual {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    Xsum Q r=rootP Q r^2*c Q r:=by
  unfold Xsum c w
  rw [X_actual rp qp 0,X_actual rp qp 1,X_actual rp qp 2]
  ring
theorem exp_half {x:ℝ}(xp:0<x):exp (log x/2)=sqrt x:=by
  apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
  rw [←exp_nat_mul,sq_sqrt xp.le]
  norm_num
  rw [show 2*(log x/2)=log x by ring,exp_log xp]
theorem actual_lapse_factor {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    exp (-V Q M L r)=sqrt (Fbar Q M r)*rootP Q r^2/(L*r):=by
  have f:0<Fbar Q M r:=div_pos dp (Ppos rp qp)
  have h:sqrt (D Q M r)=sqrt (Fbar Q M r)*rootP Q r^3:=by
    rw [root_three rp qp,entropy0,←sqrt_mul f.le,Fbar]
    field_simp [(Ppos rp qp).ne']
  unfold V
  rw [show -(-log (D Q M r)/2+log L+log r+log (P Q r)/6)=
    log (D Q M r)/2-(log L+log r+log (P Q r)/6) by ring,exp_sub,exp_add,exp_add,
    exp_half dp,exp_log lp,exp_log rp,h,←rootP]
  field_simp [lp.ne',rp.ne',(root_pos Q r).ne'] <;>ring
theorem actual_cutoff_Efactor {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    3*exp (-V Q M L r)*WD Q r=Xsum Q r/L*sqrt (Fbar Q M r):=by
  rw [actual_lapse_factor lp rp qp dp,Xsum_actual rp qp]
  unfold WD
  field_simp [lp.ne',rp.ne'] <;>ring
theorem actual_cutoff_Pfactor {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    exp (-V Q M L r)*(UD Q M r+2*WD Q r)=
      Xsum Q r/(L*sqrt (Fbar Q M r))-M/(L*rootP Q r^4*sqrt (Fbar Q M r)):=by
  have fp:0<Fbar Q M r:=div_pos dp (Ppos rp qp)
  have se:sqrt (Fbar Q M r)^2*P Q r=D Q M r:=by rw [sq_sqrt fp.le,Fbar];field_simp [(Ppos rp qp).ne']
  have pe:=root_six rp qp
  rw [actual_lapse_factor lp rp qp dp,Xsum_actual rp qp]
  unfold UD Z DD
  field_simp [lp.ne',rp.ne',dp.ne',(root_pos Q r).ne',(sqrt_pos.mpr fp).ne']
  -- Substitute the exact two identities before polynomial normalization.
  rw [←se,←pe]
  ring
def scalarCT(L:ℝ)(Q:Charge)(r:ℝ):ℝ:=superW L (fun i=>lX Q i r)
def BYcutEnergy(Q:Charge)(M L G r:ℝ):ℝ:=
  BrownYork G (U Q M L r) (V Q M L r) (W Q L r) (UD Q M r) (VD Q M r) (WD Q r)
    (scalarCT L Q r) .t .t /exp (2*U Q M L r)
def BYcutPressure(Q:Charge)(M L G r:ℝ):ℝ:=
  BrownYork G (U Q M L r) (V Q M L r) (W Q L r) (UD Q M r) (VD Q M r) (WD Q r)
    (scalarCT L Q r) (.x 0) (.x 0)/exp (2*W Q L r)
theorem actual_cutoff_energy {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(G:ℝ):
    BYcutEnergy Q M L G r=Xsum Q r*(1-sqrt (Fbar Q M r))/(8*π*G*L):=by
  unfold BYcutEnergy
  rw [true_BY_energy,actual_cutoff_Efactor lp rp qp dp]
  unfold scalarCT superW Xsum
  ring
theorem actual_cutoff_pressure {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(G:ℝ):
    BYcutPressure Q M L G r=(Xsum Q r*(1/sqrt (Fbar Q M r)-1)-
      M/(rootP Q r^4*sqrt (Fbar Q M r)))/(8*π*G*L):=by
  unfold BYcutPressure
  rw [true_BY_pressure,actual_cutoff_Pfactor lp rp qp dp]
  unfold scalarCT superW Xsum
  ring
#print axioms actual_lapse_factor
#print axioms actual_cutoff_energy
#print axioms actual_cutoff_pressure
end AdS5CFT4.Moduli.STU
