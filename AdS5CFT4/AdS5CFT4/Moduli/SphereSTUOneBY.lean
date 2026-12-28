import AdS5CFT4.Moduli.SphereSTUOneThermo
/-! Spherical one-charge Brown–York boundary energy, in the same
supersymmetric finite scalar scheme used in the planar STU proof.
Counterterm coefficient ΣX_i/L is a physical scheme input, and
the intrinsic S³ curvature contributes +3L/(2c²) to the unit
timelike component. The extrinsic curvature comes from the
actual measured metric, not from the ADM mass formula. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set MeasureTheory
open scoped Topology

def cRad(q r:ℝ):ℝ:=r*R q r
def aRad(L m q r:ℝ):ℝ:=sqrt (f L m q r)/R q r^2
def nRad(L m q r:ℝ):ℝ:=sqrt (f L m q r)/R q r
def xsum(q r:ℝ):ℝ:=X q r 0+X q r 1+X q r 2
def unitK(L m q r:ℝ):ℝ:=nRad L m q r*deriv (cRad q) r/cRad q r
def unitEnergy(L m q r:ℝ):ℝ:=
  -3*unitK L m q r+xsum q r/L+3*L/(2*cRad q r^2)
def byCut(G L m q r:ℝ):ℝ:=
  normK G*aRad L m q r*cRad q r^3*unitEnergy L m q r

def warg(L m q s:ℝ):ℝ:=1+L^2*s*(1-m*s)/(1+q*s)
def w(L m q s:ℝ):ℝ:=sqrt (warg L m q s)
def rr(q s:ℝ):ℝ:=exp (log (1+q*s)/3)
def B(L m q s:ℝ):ℝ:=
  3/2*rr q s-((3+2*q*s)/(1+q*s))*(1-m*s)/(1+w L m q s)

theorem cRad_jet{q r:ℝ}(qp:0≤q)(rp:0<r):
    HasDerivAt (cRad q) (R q r+r*(R q r*(-2*q/r^3)/(6*H q r))) r:=by
  apply ((hasDerivAt_id' r).fun_mul (R_jet qp rp)).congr_deriv
  ring

theorem warg_exact{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r):
    warg L m q (1/r^2)=L^2*f L m q r/(r^2*H q r):=by
  have Hn:1+q*(1/r^2)≠0:=by
    have E:1+q*(1/r^2)=H q r:=by unfold H;ring
    rw [E];exact (H_pos qp rp).ne'
  unfold warg f H
  field_simp [rp.ne',Lp.ne',Hn,(H_pos qp rp).ne'] <;>ring

theorem w_exact{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    w L m q (1/r^2)=L*sqrt (f L m q r)/(r*R q r^3):=by
  unfold w
  rw [warg_exact Lp qp rp]
  apply (sqrt_eq_iff_eq_sq (by positivity [H_pos qp rp]) (by positivity [R_pos q r])).mpr
  rw [div_pow,mul_pow,mul_pow,sq_sqrt fp.le,←pow_mul,show 3*2=6 by decide,R_six qp rp]

theorem measured_unitK{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    3*unitK L m q r=xsum q r/L*w L m q (1/r^2):=by
  rw [w_exact Lp qp rp fp]
  have V:R q r^2/H q r=1/R q r^4:=by
    rw [←R_six qp rp]
    field_simp [(R_pos q r).ne'] <;>ring
  have U:3-q/(r^2*H q r)=2+1/H q r:=by
    have E:H q r*r^2=r^2+q:=by unfold H;field_simp [rp.ne'] <;>ring
    field_simp [rp.ne',(H_pos qp rp).ne']
    linarith
  have S:R q r^2*(3-q/(r^2*H q r))=xsum q r:=by
    rw [U,mul_add,mul_one_div,V]
    simp [xsum,X]
    ring
  rw [←S]
  unfold unitK nRad
  rw [(cRad_jet qp rp).deriv]
  unfold cRad
  field_simp [Lp.ne',rp.ne',(R_pos q r).ne',(H_pos qp rp).ne'] <;>ring

theorem Xsum_measured{q r:ℝ}(qp:0≤q)(rp:0<r):
    R q r^4*xsum q r=3+2*q/r^2:=by
  unfold xsum X
  simp
  have K:R q r^4*(1/R q r^4+R q r^2+R q r^2)=1+2*R q r^6:=by
    field_simp [(R_pos q r).ne'] <;>ring
  rw [←one_div,K,R_six qp rp]
  unfold H
  ring

theorem rr_measured{q r:ℝ}(qp:0≤q)(rp:0<r):rr q (1/r^2)=R q r^2:=by
  unfold rr R
  rw [←exp_nat_mul]
  congr 1
  norm_num
  rw [show 1+q*(r^2)⁻¹=H q r by unfold H;ring]
  ring

theorem cutoffFactor{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    aRad L m q r*cRad q r^3=
      r^4*R q r^4*w L m q (1/r^2)/L:=by
  rw [w_exact Lp qp rp fp]
  unfold aRad cRad
  field_simp [Lp.ne',rp.ne',(R_pos q r).ne'] <;>ring

theorem rationalizeW{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r):
    1-w L m q (1/r^2)=
     -(L^2*(1/r^2)*(1-m*(1/r^2))/((1+q*(1/r^2))*(1+w L m q (1/r^2)))):=by
  have P:0<warg L m q (1/r^2):=by
    rw [warg_exact Lp qp rp]
    positivity [H_pos qp rp]
  have E:1+q*(1/r^2)=H q r:=by unfold H;ring
  have W:0≤w L m q (1/r^2):=sqrt_nonneg _
  have K:w L m q (1/r^2)^2=warg L m q (1/r^2):=sq_sqrt P.le
  rw [←neg_div]
  have D:1+q*(1/r^2)≠0:=by rw [E];exact (H_pos qp rp).ne'
  apply (eq_div_iff (mul_ne_zero D (by positivity : 1+w L m q (1/r^2) ≠ 0))).mpr
  -- Multiply out conjugate square before removing charge denominator.
  calc
    _=(1-w L m q (1/r^2)^2)*(1+q*(1/r^2)):=by ring
    _=_:=by
      rw [K];unfold warg
      field_simp [show 1+q*(1/r^2)≠0 from by rw [E];exact (H_pos qp rp).ne'] <;>ring

theorem by_rationalized{L m q r:ℝ}(Lp:0<L)(qp:0≤q)(rp:0<r)(fp:0<f L m q r)(G:ℝ):
    byCut G L m q r=normK G*w L m q (1/r^2)*(B L m q (1/r^2)/(1/r^2)):=by
  unfold byCut unitEnergy
  rw [mul_assoc (normK G) (aRad L m q r),cutoffFactor Lp qp rp fp,show -3*unitK L m q r= -(3*unitK L m q r) by ring,measured_unitK Lp qp rp fp]
  have K:R q r^4*xsum q r=3+2*q/r^2:=Xsum_measured qp rp
  rw [show - (xsum q r/L*w L m q (1/r^2))+xsum q r/L+3*L/(2*cRad q r^2)=
      xsum q r/L*(1-w L m q (1/r^2))+3*L/(2*cRad q r^2) by ring]
  calc
    _=normK G*(r^4*w L m q (1/r^2)/L)*
      (R q r^4*xsum q r/L*(1-w L m q (1/r^2))+3*L*R q r^2/(2*r^2)):=by
      unfold cRad
      field_simp [Lp.ne',rp.ne',(R_pos q r).ne'] <;>ring
    _=_:=by
      rw [K,rationalizeW Lp qp rp fp]
      unfold B
      rw [rr_measured qp rp]
      have E:1+q*(1/r^2)=H q r:=by unfold H;ring
      have W:0≤w L m q (1/r^2):=sqrt_nonneg _
      field_simp [Lp.ne',rp.ne',show 1+q*(1/r^2)≠0 from by rw [E];exact (H_pos qp rp).ne',
        show 1+w L m q (1/r^2)≠0 by positivity] <;>ring

#print axioms measured_unitK
#print axioms by_rationalized
end AdS5CFT4.Moduli.SphereSTUOne
