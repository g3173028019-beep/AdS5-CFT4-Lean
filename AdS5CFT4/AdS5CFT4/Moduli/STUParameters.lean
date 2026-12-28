import AdS5CFT4.Moduli.STUStaticGeometry
/-! The actual three harmonic functions of the STU planar black brane.
M=μL², P=Π(r²+qᵢ), D=P−M r². The chosen logarithmic variables absorb
the fractional H-powers without differentiating through branch choices.
Work at positive exterior r with D>0 and qᵢ≥0. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Set Filter
open scoped Topology BigOperators
abbrev Charge:=Fin 3→ℝ
def B(Q:Charge)(r:ℝ)(i:Fin 3):ℝ:=r^2+Q i
def P(Q:Charge)(r:ℝ):ℝ:=B Q r 0*B Q r 1*B Q r 2
def D(Q:Charge)(M r:ℝ):ℝ:=P Q r-M*r^2
def w(Q:Charge)(r:ℝ)(i:Fin 3):ℝ:=(B Q r i)⁻¹
def c(Q:Charge)(r:ℝ):ℝ:=w Q r 0+w Q r 1+w Q r 2
def c2(Q:Charge)(r:ℝ):ℝ:=w Q r 0^2+w Q r 1^2+w Q r 2^2
def bsum(Q:Charge)(r:ℝ):ℝ:=B Q r 0+B Q r 1+B Q r 2
def qs(Q:Charge)(r:ℝ):ℝ:=Q 0*w Q r 0^2+Q 1*w Q r 1^2+Q 2*w Q r 2^2
theorem Bpos {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):0<B Q r i:=by unfold B;exact add_pos_of_pos_of_nonneg (sq_pos_of_pos rp) (qp i)
theorem Ppos {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):0<P Q r:=by unfold P;positivity [Bpos rp qp 0,Bpos rp qp 1,Bpos rp qp 2]
theorem B_jet(Q:Charge)(r:ℝ)(i:Fin 3):HasDerivAt (fun z=>B Q z i) (2*r) r:=by
  apply ((hasDerivAt_pow 2 r).add_const (Q i)).congr_deriv;norm_num
theorem w_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    HasDerivAt (fun z=>w Q z i) (-2*r*w Q r i^2) r:=by
  apply ((B_jet Q r i).inv (Bpos rp qp i).ne').congr_deriv
  unfold w;ring
theorem c_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):HasDerivAt (c Q) (-2*r*c2 Q r) r:=by
  apply (((w_jet rp qp 0).add (w_jet rp qp 1)).add (w_jet rp qp 2)).congr_deriv
  unfold c2;ring
theorem P_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    HasDerivAt (P Q) (2*r*P Q r*c Q r) r:=by
  apply (((B_jet Q r 0).fun_mul (B_jet Q r 1)).fun_mul (B_jet Q r 2)).congr_deriv
  unfold P c w
  field_simp [(Bpos rp qp 0).ne',(Bpos rp qp 1).ne',(Bpos rp qp 2).ne'] <;>ring
def PD(Q:Charge)(r:ℝ):ℝ:=2*r*P Q r*c Q r
def DD(Q:Charge)(M r:ℝ):ℝ:=2*r*(P Q r*c Q r-M)
def DDD(Q:Charge)(M r:ℝ):ℝ:=2*(P Q r*c Q r-M)+4*r^2*P Q r*(c Q r^2-c2 Q r)
theorem D_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(M:ℝ):
    HasDerivAt (D Q M) (DD Q M r) r:=by
  apply ((P_jet rp qp).sub ((hasDerivAt_pow 2 r).const_mul M)).congr_deriv
  unfold DD;norm_num;ring
theorem DD_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(M:ℝ):
    HasDerivAt (DD Q M) (DDD Q M r) r:=by
  apply ((((hasDerivAt_id r).const_mul 2).fun_mul (((P_jet rp qp).fun_mul (c_jet rp qp)).sub_const M))).congr_deriv
  unfold DDD;simp only [id_eq];ring
theorem bsum_identity {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    P Q r*(c Q r^2-c2 Q r)=2*bsum Q r:=by
  unfold P c c2 bsum w
  field_simp [(Bpos rp qp 0).ne',(Bpos rp qp 1).ne',(Bpos rp qp 2).ne'] <;>ring
theorem qs_identity {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    c Q r-r^2*c2 Q r=qs Q r:=by
  unfold c c2 qs w
  have e(i:Fin 3): (B Q r i)⁻¹-r^2*((B Q r i)⁻¹)^2=Q i*((B Q r i)⁻¹)^2:=by
    field_simp [(Bpos rp qp i).ne'];unfold B;ring
  linear_combination e 0+e 1+e 2
def U(Q:Charge)(M L r:ℝ):ℝ:=log (D Q M r)/2-log L-log (P Q r)/3
def V(Q:Charge)(M L r:ℝ):ℝ:= -log (D Q M r)/2+log L+log r+log (P Q r)/6
def W(Q:Charge)(L r:ℝ):ℝ:=log (P Q r)/6-log L
def lX(Q:Charge)(i:Fin 3)(r:ℝ):ℝ:=log (P Q r)/3-log (B Q r i)
def Z(Q:Charge)(M r:ℝ):ℝ:=DD Q M r/(2*D Q M r)
def WD(Q:Charge)(r:ℝ):ℝ:=r*c Q r/3
def UD(Q:Charge)(M r:ℝ):ℝ:=Z Q M r-2*WD Q r
def VD(Q:Charge)(M r:ℝ):ℝ:= -Z Q M r+1/r+WD Q r
def XD(Q:Charge)(i:Fin 3)(r:ℝ):ℝ:=2*r*(c Q r/3-w Q r i)
def ZD(Q:Charge)(M r:ℝ):ℝ:=DDD Q M r/(2*D Q M r)-(DD Q M r)^2/(2*D Q M r^2)
def WDD(Q:Charge)(r:ℝ):ℝ:=(c Q r-2*r^2*c2 Q r)/3
def UDD(Q:Charge)(M r:ℝ):ℝ:=ZD Q M r-2*WDD Q r
def VDD(Q:Charge)(M r:ℝ):ℝ:= -ZD Q M r-1/r^2+WDD Q r
def XDD(Q:Charge)(i:Fin 3)(r:ℝ):ℝ:=2*(c Q r/3-w Q r i)+4*r^2*(w Q r i^2-c2 Q r/3)
theorem U_jet {Q:Charge}{M L r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    HasDerivAt (U Q M L) (UD Q M r) r:=by
  have dD:=((D_jet rp qp M).log dp.ne').div_const 2
  have dP:=((P_jet rp qp).log (Ppos rp qp).ne').div_const 3
  apply ((dD.sub_const (log L)).sub dP).congr_deriv
  unfold UD Z WD;field_simp [(Ppos rp qp).ne',dp.ne'] <;>ring
theorem V_jet {Q:Charge}{M L r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    HasDerivAt (V Q M L) (VD Q M r) r:=by
  have dD:=((D_jet rp qp M).log dp.ne').neg.div_const 2
  have dP:=((P_jet rp qp).log (Ppos rp qp).ne').div_const 6
  apply (((dD.add_const (log L)).add ((hasDerivAt_id r).log rp.ne')).add dP).congr_deriv
  unfold VD Z WD;simp only [id_eq];field_simp [(Ppos rp qp).ne',dp.ne',rp.ne'] <;>ring
theorem W_jet {Q:Charge}{L r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):HasDerivAt (W Q L) (WD Q r) r:=by
  apply ((((P_jet rp qp).log (Ppos rp qp).ne').div_const 6).sub_const (log L)).congr_deriv
  unfold WD;field_simp [(Ppos rp qp).ne'] <;>ring
theorem X_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    HasDerivAt (lX Q i) (XD Q i r) r:=by
  apply ((((P_jet rp qp).log (Ppos rp qp).ne').div_const 3).sub ((B_jet Q r i).log (Bpos rp qp i).ne')).congr_deriv
  unfold XD w;field_simp [(Ppos rp qp).ne',(Bpos rp qp i).ne'] <;>ring
theorem WD_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    HasDerivAt (WD Q) (WDD Q r) r:=by
  apply ((((hasDerivAt_id r).fun_mul (c_jet rp qp)).div_const 3)).congr_deriv
  unfold WDD;simp only [id_eq];ring
theorem Z_jet {Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    HasDerivAt (Z Q M) (ZD Q M r) r:=by
  apply ((DD_jet rp qp M).div ((D_jet rp qp M).const_mul 2) (mul_ne_zero (by norm_num) dp.ne')).congr_deriv
  unfold ZD;field_simp [dp.ne'] <;>ring
theorem UD_jet {Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    HasDerivAt (UD Q M) (UDD Q M r) r:=(Z_jet rp qp dp).sub ((WD_jet rp qp).const_mul 2)
theorem VD_jet {Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r):
    HasDerivAt (VD Q M) (VDD Q M r) r:=by
  have d:HasDerivAt (fun z:ℝ=>1/z) (-1/r^2) r:=by
    simp only [one_div]
    apply (hasDerivAt_inv rp.ne').congr_deriv
    ring
  apply (((Z_jet rp qp dp).neg.add d).add (WD_jet rp qp)).congr_deriv
  unfold VDD;ring
theorem XD_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    HasDerivAt (XD Q i) (XDD Q i r) r:=by
  apply ((((hasDerivAt_id r).const_mul 2).fun_mul (((c_jet rp qp).div_const 3).sub (w_jet rp qp i)))).congr_deriv
  unfold XDD;simp only [id_eq,Pi.sub_apply];ring
#print axioms P_jet
#print axioms DD_jet
#print axioms bsum_identity
#print axioms U_jet
#print axioms V_jet
#print axioms W_jet
#print axioms X_jet
#print axioms UDD
#print axioms XD_jet
end AdS5CFT4.Moduli.STU
