import AdS5CFT4.Gauge.CCLPMetric
/-! Actual two-angle block from original CCLP metric, with the
intrinsic polar direction retained. In particular the horizon area
coefficient is obtained by computing this block determinant, rather
than importing Eq.(22) as an angular-area assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLP
open Real
def angularA(a b m q x s:ℝ):ℝ:= (x+a^2)*xi a*(rho a b x s)^2+
    2*q*a*b*s*xi a*rho a b x s+shapeF a b m q x s*a^2*s
def angularB(a b m q x s:ℝ):ℝ:= (x+b^2)*xi b*(rho a b x s)^2+
    2*q*a*b*(1-s)*xi b*rho a b x s+shapeF a b m q x s*b^2*(1-s)
def angularC(a b m q x s:ℝ):ℝ:=q*rho a b x s*(b^2*xi a+a^2*xi b)+shapeF a b m q x s*a*b
theorem actual_angular_components {a b m q x s:ℝ}(A:xi a≠0)(B:xi b≠0)(R:rho a b x s≠0):
    gcomp a b m q x s 2 2=s*angularA a b m q x s/(xi a^2*(rho a b x s)^2)∧
    gcomp a b m q x s 3 3=(1-s)*angularB a b m q x s/(xi b^2*(rho a b x s)^2)∧
    gcomp a b m q x s 2 3=s*(1-s)*angularC a b m q x s/(xi a*xi b*(rho a b x s)^2):=by
  unfold gcomp tangentMetric nu omega electricForm angularA angularB angularC
  norm_num [unit,omega]
  constructor
  · field_simp [A,B,R];ring
  constructor <;>field_simp [A,B,R] <;>ring
def angularDet(a b m q x s:ℝ):ℝ:=
    gcomp a b m q x s 2 2*gcomp a b m q x s 3 3-(gcomp a b m q x s 2 3)^2
def horizonVolumeSq(a b s:ℝ):ℝ:=
    rho a b (h a b) s/dTheta a b s*angularDet a b (mass a b) (charge a b) (h a b) s
def horizonFactor(a b s:ℝ):ℝ:=1+a*(1-s)+b*s
def prodP(a b:ℝ):ℝ:=(1+a)*(1+b)
def normA(a b s:ℝ):ℝ:=
    (a+b)*(1+a)*xi a*(horizonFactor a b s)^2+
      2*prodP a b*a*b*s*xi a*horizonFactor a b s+(prodP a b)^2*(2*horizonFactor a b s-1)*a^2*s
def normB(a b s:ℝ):ℝ:=
    (a+b)*(1+b)*xi b*(horizonFactor a b s)^2+
      2*prodP a b*a*b*(1-s)*xi b*horizonFactor a b s+(prodP a b)^2*(2*horizonFactor a b s-1)*b^2*(1-s)
def normC(a b s:ℝ):ℝ:=prodP a b*horizonFactor a b s*(b^2*xi a+a^2*xi b)+
    (prodP a b)^2*(2*horizonFactor a b s-1)*a*b
theorem horizon_measured_factors(a b s:ℝ):
    rho a b (h a b) s=(a+b)*horizonFactor a b s∧
    shapeF a b (mass a b) (charge a b) (h a b) s=(a+b)^2*(prodP a b)^2*(2*horizonFactor a b s-1)∧
    h a b+a^2=(a+b)*(1+a)∧h a b+b^2=(a+b)*(1+b):=by
  unfold rho shapeF h mass charge AdS5CFT4.SUSY.IndexHorizon.rad2 AdS5CFT4.SUSY.IndexHorizon.m0
    AdS5CFT4.SUSY.IndexHorizon.q0 horizonFactor prodP
  exact ⟨by ring,by unfold rho;ring,by ring,by ring⟩
theorem horizon_angular_factors(a b s:ℝ):
    angularA a b (mass a b) (charge a b) (h a b) s=(a+b)^2*normA a b s∧
    angularB a b (mass a b) (charge a b) (h a b) s=(a+b)^2*normB a b s∧
    angularC a b (mass a b) (charge a b) (h a b) s=(a+b)^2*normC a b s:=by
  obtain ⟨R,F,X,Y⟩:=horizon_measured_factors a b s
  unfold angularA angularB angularC normA normB normC
  rw [R,F,X,Y]
  change _∧_∧_
  unfold charge AdS5CFT4.SUSY.IndexHorizon.q0 prodP
  exact ⟨by ring,by ring,by ring⟩
theorem actual_horizon_polynomial(a b s:ℝ):
    normA a b s*normB a b s-s*(1-s)*(normC a b s)^2=
      (a+b)*(horizonFactor a b s)^3*dTheta a b s*h a b*(prodP a b)^2:=by
  unfold normA normB normC horizonFactor dTheta h prodP xi AdS5CFT4.SUSY.IndexHorizon.rad2 AdS5CFT4.SUSY.IndexHorizon.Xi
  ring
theorem original_induced_det {a b s:ℝ}(al:-1<a)(au:a<1)(bl:-1<b)(bu:b<1)(hp:0<h a b)(sp:0<s)(su:s<1):
    horizonVolumeSq a b s=(a+b)^2*h a b*s*(1-s)/((1-a)^2*(1-b)^2):=by
  have A:=xi_pos al au
  have B:=xi_pos bl bu
  have R:=rho_pos (a:=a) (b:=b) hp sp.le su.le
  have D:=dtheta_pos A B sp.le su.le
  have AB:=h_implies_sum_pos al au bl bu hp
  obtain ⟨AA,BB,CC⟩:=actual_angular_components (m:=mass a b) (q:=charge a b) A.ne' B.ne' R.ne'
  unfold horizonVolumeSq angularDet
  rw [AA,BB,CC]
  obtain ⟨HA,HB,HC⟩:=horizon_angular_factors a b s
  rw [HA,HB,HC,(horizon_measured_factors a b s).1]
  have H:0<horizonFactor a b s:=by
    unfold horizonFactor
    have E:0<(1+a)*(1-s)+(1+b)*s:=add_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) sp)
    linarith
  have M:rho a b (h a b) s=(a+b)*horizonFactor a b s:=(horizon_measured_factors a b s).1
  calc
    _=(a+b)*s*(1-s)*(normA a b s*normB a b s-s*(1-s)*(normC a b s)^2)/
      (xi a^2*xi b^2*(horizonFactor a b s)^3*dTheta a b s):=by
        field_simp [A.ne',B.ne',D.ne',AB.ne',H.ne'] <;>ring
    _=_:=by
      rw [actual_horizon_polynomial]
      field_simp [A.ne',B.ne',D.ne',AB.ne',H.ne',show 1-a≠0 by linarith,show 1-b≠0 by linarith]
      unfold prodP xi AdS5CFT4.SUSY.IndexHorizon.Xi
      ring
#print axioms actual_angular_components
#print axioms original_induced_det
end AdS5CFT4.Gauge.CCLP
