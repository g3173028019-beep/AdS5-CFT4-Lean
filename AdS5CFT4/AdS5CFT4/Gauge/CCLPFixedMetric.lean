import AdS5CFT4.Gauge.CCLPFixedCharges
import AdS5CFT4.Gauge.CCLPAngular
/-! Original equal-spin NONextremal tangent metric in Hopf variables,
from the independently reconstructed general CCLP Eq.(1).
No BPS relation substituted. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real
def R(b x:ℝ):ℝ:=x+b^2
def FF(b qv mv x:ℝ):ℝ:=(2*mv+2*b^2*qv)*R b x-qv^2
def D(b x:ℝ):ℝ:=R b x/X b
def K(b qv mv x:ℝ):ℝ:=2*qv*b^2/(R b x*X b)+FF b qv mv x*b^2/(R b x)^2/(X b)^2
def A(b qv mv x:ℝ):ℝ:= -(1+x)/X b+FF b qv mv x/(R b x)^2/(X b)^2
def B(b qv mv x:ℝ):ℝ:= -qv*b/(X b*R b x)-FF b qv mv x*b/(R b x)^2/(X b)^2
def cap(b qv mv x:ℝ):ℝ:=D b x+K b qv mv x
def areaN(b qv x:ℝ):ℝ:=(R b x)^2+b^2*qv

theorem actual_equal_tangent {b qv mv x s:ℝ}(Xn:X b≠0)(Rn:R b x≠0)
    (u v:AdS5CFT4.Gauge.CCLP.Ang→ℝ):
    AdS5CFT4.Gauge.CCLP.tangentMetric b b mv qv x s u v =
      A b qv mv x*u 0*v 0+B b qv mv x*(u 0*(s*v 2+(1-s)*v 3)+v 0*(s*u 2+(1-s)*u 3))+
      K b qv mv x*(s*u 2+(1-s)*u 3)*(s*v 2+(1-s)*v 3)+
      D b x*(u 1*v 1+s*u 2*v 2+(1-s)*u 3*v 3):=by
  have Xeq:AdS5CFT4.Gauge.CCLP.xi b=X b:=rfl
  have Req:AdS5CFT4.Gauge.CCLP.rho b b x s=R b x:=by unfold AdS5CFT4.Gauge.CCLP.rho R;ring
  have Teq:AdS5CFT4.Gauge.CCLP.dTheta b b s=X b:=by unfold AdS5CFT4.Gauge.CCLP.dTheta X;ring
  unfold AdS5CFT4.Gauge.CCLP.tangentMetric AdS5CFT4.Gauge.CCLP.shapeF
    AdS5CFT4.Gauge.CCLP.electricForm AdS5CFT4.Gauge.CCLP.omega AdS5CFT4.Gauge.CCLP.nu
  rw [Xeq,Req,Teq]
  unfold A B K FF D
  field_simp [Xn,Rn]
  unfold R
  ring

theorem actual_time_fibre_det {b qv mv x:ℝ}(Xn:X b≠0)(Rn:R b x≠0):
    A b qv mv x*cap b qv mv x-(B b qv mv x)^2=
      -horizonP b qv mv x/((X b)^2*R b x):=by
  unfold A B cap D K FF horizonP
  field_simp [Xn,Rn]
  unfold R X
  ring

theorem cap_polynomial {b qv mv x:ℝ}(Xn:X b≠0)(Rn:R b x≠0)(xp:0<x):
    cap b qv mv x-(areaN b qv x)^2/(x*(X b)^2*(R b x)^2)
      = -b^2*horizonP b qv mv x/(x*(X b)^2*R b x):=by
  unfold cap D K FF areaN horizonP
  field_simp [Xn,Rn,xp.ne']
  unfold R X
  ring

theorem cap_on_horizon {b qv mv x:ℝ}(Xn:X b≠0)(Rn:R b x≠0)(xp:0<x)
    (H:horizonP b qv mv x=0):
    cap b qv mv x=(areaN b qv x)^2/(x*(X b)^2*(R b x)^2):=by
  have E:=cap_polynomial Xn Rn xp (qv:=qv) (mv:=mv)
  rw [H,mul_zero,zero_div] at E
  linarith

def lapse2(b qv mv x:ℝ):ℝ:= -(A b qv mv x)+(B b qv mv x)^2/cap b qv mv x
def xMetric(b qv mv x:ℝ):ℝ:=R b x/(4*horizonP b qv mv x)
def coRot(b qv mv x:ℝ):ℝ:= -B b qv mv x/cap b qv mv x

theorem actual_lapse2 {b qv mv x:ℝ}(Xn:X b≠0)(Rn:R b x≠0)(Cn:cap b qv mv x≠0):
    lapse2 b qv mv x=horizonP b qv mv x/((X b)^2*R b x*cap b qv mv x):=by
  have E:=actual_time_fibre_det Xn Rn (qv:=qv) (mv:=mv)
  unfold lapse2
  field_simp [Xn,Rn,Cn] at E ⊢
  linarith

theorem actual_corot_norm {b qv mv x s:ℝ}(Xn:X b≠0)(Rn:R b x≠0)(Cn:cap b qv mv x≠0):
    let w:AdS5CFT4.Gauge.CCLP.Ang→ℝ:=![1,0,coRot b qv mv x,coRot b qv mv x]
    AdS5CFT4.Gauge.CCLP.tangentMetric b b mv qv x s w w= -lapse2 b qv mv x:=by
  dsimp only
  rw [actual_equal_tangent Xn Rn]
  norm_num [coRot,lapse2]
  field_simp [Cn]
  unfold cap
  ring

theorem actual_radial_x_pullback {b qv mv x:ℝ}(xp:0<x)
    (P:horizonP b qv mv x≠0):
    (R b x/(horizonP b qv mv x/x))*(1/(2*sqrt x))^2=xMetric b qv mv x:=by
  unfold xMetric
  rw [div_pow,mul_pow,sq_sqrt xp.le]
  field_simp [xp.ne',P]
  norm_num

#print axioms actual_equal_tangent
#print axioms actual_time_fibre_det
#print axioms cap_on_horizon
#print axioms actual_corot_norm
#print axioms actual_radial_x_pullback
end AdS5CFT4.Gauge.CCLPFixed
