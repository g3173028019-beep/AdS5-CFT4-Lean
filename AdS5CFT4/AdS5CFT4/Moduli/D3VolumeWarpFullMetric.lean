import AdS5CFT4.Moduli.D3VolumeWarpFirstOrder
import AdS5CFT4.Moduli.D3VolumeWarpEH
/-! The original asymptotically flat D3 harmonic function (including 1)
is independently decomposed into the five-dimensional Einstein-frame
metric and the genuine bulk S⁵ volume mode. This is an equality of the
actual metric on arbitrary tangent pairs and not merely matching
radial coefficients. The exterior radius r>0 is kept distinct from
the proper Einstein-frame radial coordinate. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Real

def fullH(L r:ℝ):ℝ:=1+L^4/r^4
def fullU(L r:ℝ):ℝ:=log (1+r^4/L^4)/4
def fullA(L r:ℝ):ℝ:=log (r/L)+2*fullU L r/3
def properSlope(L r:ℝ):ℝ:=L/r*exp (8*fullU L r/3)
def dFullU(L r:ℝ):ℝ:=r^3/(L^4+r^4)
def dFullA(L r:ℝ):ℝ:=1/r+2*dFullU L r/3
theorem fullU_exp {L r:ℝ}(lp:0<L)(rp:0<r):
    exp (4*fullU L r)=1+r^4/L^4:=by
  unfold fullU
  rw [show 4*(log (1+r^4/L^4)/4)=log (1+r^4/L^4) by ring,exp_log (by positivity)]
theorem fullU_nonneg {L r:ℝ}(lp:0<L)(rp:0<r):0≤fullU L r:=by
  unfold fullU
  have h:1≤1+r^4/L^4:=by linarith [show 0≤r^4/L^4 by positivity]
  positivity [log_nonneg h]
theorem fullU_neg_exp {L r:ℝ}(lp:0<L)(rp:0<r):
    exp (-4*fullU L r)=L^4/(L^4+r^4):=by
  rw [show -4*fullU L r= -(4*fullU L r) by ring,exp_neg,fullU_exp lp rp]
  field_simp [lp.ne',show L^4+r^4≠0 by positivity]
theorem fullH_sqrt {L r:ℝ}(lp:0<L)(rp:0<r):
    sqrt (fullH L r)=L^2/r^2*exp (2*fullU L r):=by
  apply (sqrt_eq_iff_eq_sq (by unfold fullH;positivity) (by positivity)).mpr
  rw [mul_pow,←exp_natCast_mul]
  push_cast
  rw [show 2*(2*fullU L r)=4*fullU L r by ring,fullU_exp lp rp]
  unfold fullH
  field_simp [lp.ne',rp.ne'];ring
theorem outer_coefficient {L r:ℝ}(lp:0<L)(rp:0<r):
    exp (-10*fullU L r/3)*exp (2*fullA L r)=(sqrt (fullH L r))⁻¹:=by
  unfold fullA
  rw [fullH_sqrt lp rp,←exp_add]
  have e: -10*fullU L r/3+2*(log (r/L)+2*fullU L r/3)=
      2*log (r/L) - 2*fullU L r:=by ring
  rw [e,sub_eq_add_neg,exp_add,show exp (2*log (r/L))= (r/L)^2 by
    rw [show exp (2*log (r/L))=(exp (log (r/L)))^2 by simpa using exp_natCast_mul 2 (log (r/L)),
      exp_log (by positivity)],exp_neg]
  field_simp [lp.ne',rp.ne',(exp_pos _).ne']
theorem radial_coefficient {L r:ℝ}(lp:0<L)(rp:0<r):
    exp (-10*fullU L r/3)*properSlope L r^2=sqrt (fullH L r):=by
  rw [fullH_sqrt lp rp]
  unfold properSlope
  rw [mul_pow,←exp_natCast_mul]
  push_cast
  have h:exp (-10*fullU L r/3)*exp (2*(8*fullU L r/3))=exp (2*fullU L r):=by
    rw [←exp_add];ring_nf
  rw [show exp (-10*fullU L r/3)*((L/r)^2*exp (2*(8*fullU L r/3)))=
    (L/r)^2*(exp (-10*fullU L r/3)*exp (2*(8*fullU L r/3))) by ring,h]
  ring
theorem angular_coefficient {L r:ℝ}(lp:0<L)(rp:0<r):
    (breathingRadius L (fullU L r))^2=r^2*sqrt (fullH L r):=by
  unfold breathingRadius
  rw [fullH_sqrt lp rp,mul_pow,←exp_natCast_mul]
  push_cast
  field_simp [rp.ne']

theorem exact_D3_full_metric {L r:ℝ}(lp:0<L)(rp:0<r)
    (v w:AdS5CFT4.Moduli.FourTangent)(dr dr':ℝ)(ω:AdS5CFT4.Moduli.FiveSphere)
    (p q:AdS5CFT4.Moduli.D3Transverse)
    (hp:AdS5CFT4.Moduli.sphereTangent ω p)(hq:AdS5CFT4.Moduli.sphereTangent ω q):
    AdS5CFT4.Moduli.d3MetricPair (fullH L r) v w
       (AdS5CFT4.Moduli.radialAngularTangent r dr ω p)
       (AdS5CFT4.Moduli.radialAngularTangent r dr' ω q)=
      exp (-10*fullU L r/3)*(exp (2*fullA L r)*AdS5CFT4.Moduli.minkowski4 v w+
        (properSlope L r*dr)*(properSlope L r*dr'))+
        (breathingRadius L (fullU L r))^2*inner ℝ p q:=by
  rw [AdS5CFT4.Moduli.d3MetricPair,AdS5CFT4.Moduli.radialAngular_pair _ _ _ _ _ _ hp hq]
  rw [angular_coefficient lp rp,←outer_coefficient lp rp,←radial_coefficient lp rp]
  ring

theorem fullU_jet {L r:ℝ}(lp:0<L)(rp:0<r):HasDerivAt (fullU L) (dFullU L r) r:=by
  have h:=((((hasDerivAt_pow 4 r).div_const (L^4)).const_add 1).log (by positivity)).div_const 4
  apply h.congr_deriv
  unfold dFullU
  field_simp [lp.ne',show L^4+r^4≠0 by positivity];ring
theorem fullA_jet {L r:ℝ}(lp:0<L)(rp:0<r):HasDerivAt (fullA L) (dFullA L r) r:=by
  apply ((((hasDerivAt_id r).div_const L).log (show r/L≠0 by positivity)).add
    (((fullU_jet lp rp).const_mul 2).div_const 3)).congr_deriv
  unfold dFullA
  simp only [id_eq]
  field_simp [lp.ne',rp.ne']

theorem flow_exp_relation(U:ℝ):
    exp (8*U/3)*lowExp U=1∧exp (8*U/3)*highExp U=exp (-4*U):=by
  unfold lowExp highExp
  constructor
  · rw [←exp_add,show 8*U/3+(-8*U/3)=0 by ring,exp_zero]
  · rw [←exp_add,show 8*U/3+(-20*U/3)= -4*U by ring]
theorem properSlope_pos {L r:ℝ}(lp:0<L)(rp:0<r):0<properSlope L r:=by unfold properSlope;positivity
theorem fullD3_flow {L r:ℝ}(lp:0<L)(rp:0<r):
    dFullU L r=properSlope L r*Uflow L (fullU L r)∧
      dFullA L r=properSlope L r*Aflow L (fullU L r):=by
  obtain ⟨a,b⟩:=flow_exp_relation (fullU L r)
  have c:=fullU_neg_exp lp rp
  rw [c] at b
  have eU:properSlope L r*Uflow L (fullU L r)=
      (1-L^4/(L^4+r^4))/r:=by
    calc _=(exp (8*fullU L r/3)*lowExp (fullU L r)-exp (8*fullU L r/3)*highExp (fullU L r))/r:=by
          unfold properSlope Uflow
          field_simp [lp.ne',rp.ne']
      _=_:=by rw [a,b]
  have eA:properSlope L r*Aflow L (fullU L r)=
      (5-2*(L^4/(L^4+r^4)))/(3*r):=by
    calc _=(5*(exp (8*fullU L r/3)*lowExp (fullU L r))-2*(exp (8*fullU L r/3)*highExp (fullU L r)))/(3*r):=by
          unfold properSlope Aflow
          field_simp [lp.ne',rp.ne']
      _=_:=by rw [a,b];ring
  constructor
  · rw [eU];unfold dFullU
    field_simp [rp.ne',show L^4+r^4≠0 by positivity];ring
  · rw [eA];unfold dFullA dFullU
    field_simp [rp.ne',show L^4+r^4≠0 by positivity]
    ring

#print axioms exact_D3_full_metric
#print axioms fullD3_flow
end AdS5CFT4.Moduli.VolumeWarp
