import AdS5CFT4.Gauge.STULongConstraintPositive
/-! Original physical STU background is itself a solution
of the three-dimensional reduced Einstein equations. This is
verified independently in the exact rational metric, rather
than assuming the unperturbed source cancels in the Bianchi
linearization. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def baseRrr(M:Base)(B:BgJet):ℝ:=
  -B.A2/(2*M.A)-B.C2/(2*M.C)+B.A1^2/(4*M.A^2)+B.C1^2/(4*M.C^2)+
    B.D1*B.A1/(4*M.D*M.A)+B.D1*B.C1/(4*M.D*M.C)
theorem actual_base_Rrr(M:Base)(B:BgJet):baseRic M B 1 1=baseRrr M B:=by
  simp only [baseRic,baseRrr,ric3,secondChristoffel,christoffel,bgFirst,bgSecond,er,diag3,staticJ,Fin.sum_univ_three]
  norm_num
  field_simp [M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
theorem reduced_Rtt_shape(M:Base)(B:BgJet){r:ℝ}(rp:0<r)
    (J:B.D1=M.D*(2/r+B.C1/M.C-B.A1/M.A)):
    baseRtt M B=(B.A2-B.A1/r)/(2*M.D):=by
  unfold baseRtt;rw [J];field_simp [rp.ne',M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
theorem reduced_Rzz_shape(M:Base)(B:BgJet){r:ℝ}(rp:0<r)
    (J:B.D1=M.D*(2/r+B.C1/M.C-B.A1/M.A)):
    baseRzz M B=(-B.C2+B.C1/r+B.C1^2/M.C-B.A1*B.C1/M.A)/(2*M.D):=by
  unfold baseRzz;rw [J];field_simp [rp.ne',M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
theorem reduced_Rrr_shape(M:Base)(B:BgJet){r:ℝ}(rp:0<r)
    (J:B.D1=M.D*(2/r+B.C1/M.C-B.A1/M.A)):
    baseRrr M B= -(B.A2-B.A1/r)/(2*M.A)-(B.C2-B.C1/r)/(2*M.C)+(B.C1/M.C)^2/2:=by
  unfold baseRrr;rw [J];field_simp [rp.ne',M.Apos.ne',M.Cpos.ne',M.Dpos.ne'] <;>ring
theorem rational_logD(Q:Charge){M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    let B:=physicalBGJet Q M r
    let G:=rationalBase Q M r rp qp ap
    B.D1=G.D*(2/r+B.C1/G.C-B.A1/G.A):=by
  dsimp [physicalBGJet,rationalBase,drat1,dLog1]
  unfold PD pPoly
  field_simp [(Ppos rp qp).ne',rp.ne',ap.ne'] <;>ring
theorem second_combo(Q:Charge){M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    DDD Q M r-DD Q M r/r=8*r^2*bsum Q r∧pd2 Q r-PD Q r/r=8*r^2*bsum Q r:=by
  unfold DDD DD PD pd2
  have E:=bsum_identity rp qp
  change pPoly Q r*(c Q r^2-c2 Q r)=2*bsum Q r at E
  constructor <;>field_simp [rp.ne'] <;>linear_combination 4*r^2*E
theorem bsum_div(Q:Charge){r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):2*bsum Q r/pPoly Q r=(c Q r)^2-c2 Q r:=by
  have E:=bsum_identity rp qp
  change pPoly Q r*(c Q r^2-c2 Q r)=2*bsum Q r at E
  rw [div_eq_iff (Ppos rp qp).ne'];linear_combination -E
theorem rational_Rtt(Q:Charge){M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    baseRtt (rationalBase Q M r rp qp ap) (physicalBGJet Q M r)=4*aPoly Q M r*bsum Q r/pPoly Q r:=by
  rw [reduced_Rtt_shape _ _ rp (rational_logD Q rp qp ap)]
  change (DDD Q M r-DD Q M r/r)/(2*dRat Q M r)=_
  rw [(second_combo (M:=M) Q rp qp).1]
  unfold dRat
  field_simp [rp.ne',ap.ne',(Ppos rp qp).ne'] <;>ring
theorem rational_Rzz(Q:Charge){M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    baseRzz (rationalBase Q M r rp qp ap) (physicalBGJet Q M r)= -4*bsum Q r+2*M*qs Q r:=by
  rw [reduced_Rzz_shape _ _ rp (rational_logD Q rp qp ap)]
  change (-pd2 Q r+PD Q r/r+(PD Q r)^2/pPoly Q r-DD Q M r*PD Q r/aPoly Q M r)/(2*dRat Q M r)=_
  rw [show -pd2 Q r+PD Q r/r= -(pd2 Q r-PD Q r/r) by ring,(second_combo (M:=M) Q rp qp).2]
  have E:2*bsum Q r=pPoly Q r*(c Q r^2-c2 Q r):=by rw [bsum_identity rp qp]
  have F:=qs_identity rp qp
  rw [show PD Q r=2*r*pPoly Q r*c Q r by rfl]
  unfold DD dRat
  calc
    _= -4*aPoly Q M r*bsum Q r/pPoly Q r+2*aPoly Q M r*c Q r^2-
      2*c Q r*(pPoly Q r*c Q r-M):=by
      field_simp [rp.ne',ap.ne',(Ppos rp qp).ne'] <;>ring
    _= -4*bsum Q r+2*M*(c Q r-r^2*c2 Q r):=by
      rw [show aPoly Q M r=pPoly Q r-M*r^2 by rfl]
      field_simp [(Ppos rp qp).ne']
      linear_combination 2*M*r^2*E
    _=_:=by rw [F]
theorem rational_Rrr(Q:Charge){M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    baseRrr (rationalBase Q M r rp qp ap) (physicalBGJet Q M r)=
      -4*r^2*bsum Q r/aPoly Q M r+2*r^2*c2 Q r:=by
  rw [reduced_Rrr_shape _ _ rp (rational_logD Q rp qp ap)]
  change -(DDD Q M r-DD Q M r/r)/(2*aPoly Q M r)-(pd2 Q r-PD Q r/r)/(2*pPoly Q r)+(PD Q r/pPoly Q r)^2/2=_
  rw [(second_combo (M:=M) Q rp qp).1,(second_combo (M:=M) Q rp qp).2]
  have E:2*bsum Q r=pPoly Q r*(c Q r^2-c2 Q r):=by rw [bsum_identity rp qp]
  rw [show PD Q r=2*r*pPoly Q r*c Q r by rfl]
  field_simp [(Ppos rp qp).ne',ap.ne']
  linear_combination -4*aPoly Q M r*E
#print axioms rational_Rtt
#print axioms rational_Rzz
#print axioms rational_Rrr
end AdS5CFT4.Gauge.STULongDual
