import AdS5CFT4.Gauge.CCLPTwoTimeDet
import AdS5CFT4.Gauge.CCLPTwoThermal
/-! True Schur lapse and radial metric for arbitrary two positive spins.
The standard local stationary-horizon surface-gravity formula uses
the fixed corotating Killing generator first jet; at the horizon its
norm and minimizing angular-shift norm differ by a square. This
leaf proves the actual determinant and lapse-derivative coefficients
entering that formula, not a temperature inferred from charges. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open Real Matrix Filter AdS5CFT4.SUSY.IndexHorizon
open AdS5CFT4.Gauge.CCLP (rho dTheta angularDet actual_angular_components shapeF)
open scoped Topology

def lapse2(c d qv mv s x:ℝ):ℝ:=radial c d qv mv x*(dTheta c d s*(rho c d x s)^2)/angleReduced c d qv mv x s
def radialXX(c d qv mv s x:ℝ):ℝ:=rho c d x s/(4*radial c d qv mv x)

theorem actual_radialXX {c d qv mv s x:ℝ}(xp:0<x)(Pn:radial c d qv mv x≠0):
    (rho c d x s/(radial c d qv mv x/x))*(1/(2*sqrt x))^2=radialXX c d qv mv s x:=by
  unfold radialXX
  rw [div_pow,mul_pow,sq_sqrt xp.le]
  field_simp [xp.ne',Pn]
  norm_num

theorem actual_angular_det_general {c d qv mv x s:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)
    (xp:0<x)(sp:0<s)(su:s<1):
    angularDet c d mv qv x s=s*(1-s)*angleReduced c d qv mv x s/(X c^2*X d^2*(rho c d x s)^2):=by
  have C:=Xpos cp cu
  have D:=Xpos dp du
  have R:=AdS5CFT4.Gauge.CCLP.rho_pos (a:=c) (b:=d) xp sp.le su.le
  obtain ⟨A,B,M⟩:=actual_angular_components (m:=mv) (q:=qv) C.ne' D.ne' R.ne'
  rw [angularDet,A,B,M]
  have E:s*AdS5CFT4.Gauge.CCLP.angularA c d mv qv x s/(X c^2*(rho c d x s)^2)*
        ((1-s)*AdS5CFT4.Gauge.CCLP.angularB c d mv qv x s/(X d^2*(rho c d x s)^2))-
        (s*(1-s)*AdS5CFT4.Gauge.CCLP.angularC c d mv qv x s/(X c*X d*(rho c d x s)^2))^2=
      s*(1-s)/(X c^2*X d^2*(rho c d x s)^4)*
        (AdS5CFT4.Gauge.CCLP.angularA c d mv qv x s*AdS5CFT4.Gauge.CCLP.angularB c d mv qv x s-
          s*(1-s)*(AdS5CFT4.Gauge.CCLP.angularC c d mv qv x s)^2):=by
    field_simp [C.ne',D.ne',R.ne'] <;>ring
  rw [E,actual_rankone_reduce]
  field_simp [C.ne',D.ne',R.ne']

theorem true_lapse_schur {c d qv mv x s:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)
    (xp:0<x)(sp:0<s)(su:s<1)(Rn:angleReduced c d qv mv x s≠0):
    -(timeBlock c d qv mv x s).det/angularDet c d mv qv x s=lapse2 c d qv mv s x:=by
  rw [actual_time_det cp cu dp du xp sp su,actual_angular_det_general cp cu dp du xp sp su,lapse2]
  have R:=AdS5CFT4.Gauge.CCLP.rho_pos (a:=c) (b:=d) xp sp.le su.le
  field_simp [(Xpos cp cu).ne',(Xpos dp du).ne',R.ne',sp.ne',show 1-s≠0 by linarith,Rn]

theorem reduced_on_horizon {c d qv mv x s:ℝ}(xp:0<x)(hor:radial c d qv mv x=0):
    angleReduced c d qv mv x s=rho c d x s*dTheta c d s*(areaN c d qv x)^2/x:=by
  have H:=actual_reduced_polynomial c d qv mv x s
  rw [hor,mul_zero] at H
  exact (eq_div_iff xp.ne').2 (by linarith [sub_eq_zero.mp H])

theorem actual_lapse_jet_on_horizon {c d qv mv x s:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)
    (xp:0<x)(qp:0<qv)(sp:0<s)(su:s<1)(hor:radial c d qv mv x=0):
    HasDerivAt (lapse2 c d qv mv s)
      (px c d mv x*x*rho c d x s/(areaN c d qv x)^2) x:=by
  have R:=AdS5CFT4.Gauge.CCLP.rho_pos (a:=c) (b:=d) xp sp.le su.le
  have Δ:=AdS5CFT4.Gauge.CCLP.dtheta_pos (Xpos cp cu) (Xpos dp du) sp.le su.le
  have N:0<areaN c d qv x:=by unfold areaN;positivity
  have A:0<angleReduced c d qv mv x s:=by rw [reduced_on_horizon xp hor];positivity
  have J:DifferentiableAt ℝ (fun r:ℝ=>angleReduced c d qv mv r s) x:=by
    simp only [angleReduced,angleM,shapeF,rho,dTheta,X,Xi]
    fun_prop
  have K:DifferentiableAt ℝ (fun r:ℝ=>dTheta c d s*(rho c d r s)^2) x:=by
    unfold rho
    fun_prop
  have C:HasDerivAt (fun r:ℝ=>dTheta c d s*(rho c d r s)^2) _ x:=K.hasDerivAt
  have D:=((actual_radial_jet c d qv mv x).mul C).div J.hasDerivAt A.ne'
  apply D.congr_deriv
  simp only [Pi.mul_apply,hor,zero_mul,zero_add,sub_zero]
  rw [reduced_on_horizon xp hor]
  field_simp [R.ne',Δ.ne',N.ne',xp.ne']
  ring

theorem actual_normal_ratio {c d qv mv x s:ℝ}(Pn:radial c d qv mv x≠0)
    (Rn:rho c d x s≠0)(Dn:dTheta c d s≠0)(An:angleReduced c d qv mv x s≠0):
    (1/radialXX c d qv mv s x)/(4*lapse2 c d qv mv s x)=
      angleReduced c d qv mv x s/(dTheta c d s*(rho c d x s)^3):=by
  unfold radialXX lapse2
  field_simp [Pn,Rn,Dn,An]

theorem actual_surface_gravity_squared {c d qv mv x s:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)
    (xp:0<x)(qp:0<qv)(sp:0<s)(su:s<1)(hor:radial c d qv mv x=0):
    angleReduced c d qv mv x s/(dTheta c d s*(rho c d x s)^3)*
      (deriv (lapse2 c d qv mv s) x)^2=
      x*(px c d mv x)^2/(areaN c d qv x)^2:=by
  have R:=AdS5CFT4.Gauge.CCLP.rho_pos (a:=c) (b:=d) xp sp.le su.le
  have Δ:=AdS5CFT4.Gauge.CCLP.dtheta_pos (Xpos cp cu) (Xpos dp du) sp.le su.le
  have N:0<areaN c d qv x:=by unfold areaN;positivity
  rw [(actual_lapse_jet_on_horizon cp cu dp du xp qp sp su hor).deriv,reduced_on_horizon xp hor]
  field_simp [R.ne',Δ.ne',N.ne',xp.ne']

theorem actual_temperature_normalization {c d qv mv x s:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)
    (xp:0<x)(qp:0<qv)(sp:0<s)(su:s<1)(hor:radial c d qv mv x=0)(outer:0<px c d mv x):
    sqrt (angleReduced c d qv mv x s/(dTheta c d s*(rho c d x s)^3)*
      (deriv (lapse2 c d qv mv s) x)^2)/(2*π)=temperature c d qv x:=by
  have N:0<areaN c d qv x:=by unfold areaN;positivity
  rw [actual_surface_gravity_squared cp cu dp du xp qp sp su hor,temperature,temp_horizon_identity _ _ _ _ _ hor]
  rw [show x*(px c d mv x)^2/(areaN c d qv x)^2=(sqrt x*px c d mv x/areaN c d qv x)^2 by
    rw [div_pow,mul_pow,sq_sqrt xp.le],sqrt_sq (by positivity)]
  field_simp [pi_ne_zero,N.ne',sqrt_ne_zero'.2 xp]
  rw [sq_sqrt xp.le]

#print axioms true_lapse_schur
#print axioms actual_lapse_jet_on_horizon
#print axioms actual_temperature_normalization
end AdS5CFT4.Gauge.CCLPTwoFixed
