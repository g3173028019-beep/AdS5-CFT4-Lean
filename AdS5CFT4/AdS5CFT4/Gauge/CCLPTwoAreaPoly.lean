import AdS5CFT4.Gauge.CCLPTwoFixedCharges
import AdS5CFT4.Gauge.CCLPAngular
/-! Actual NONextremal independent-spin angular determinant.
First reduce rank-one terms before large polynomial contraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open AdS5CFT4.SUSY.IndexHorizon
open AdS5CFT4.Gauge.CCLP (rho dTheta shapeF angularA angularB angularC)
def areaN(c d qv x:ℝ):ℝ:=(x+c^2)*(x+d^2)+c*d*qv
def angleM(c d x s:ℝ):ℝ:=c^2*d^2*dTheta c d s+x*(c^2*s+d^2*(1-s)-c^2*d^2)
def angleReduced(c d qv mv x s:ℝ):ℝ:=
  X c*X d*(rho c d x s)^2*((x+c^2)*(x+d^2)+2*qv*c*d)+
    shapeF c d mv qv x s*angleM c d x s-s*(1-s)*qv^2*(c^2-d^2)^2

theorem actual_rankone_reduce(c d qv mv x s:ℝ):
    angularA c d mv qv x s*angularB c d mv qv x s-s*(1-s)*(angularC c d mv qv x s)^2=
      (rho c d x s)^2*angleReduced c d qv mv x s:=by
  unfold angularA angularB angularC angleReduced angleM
  simp only [AdS5CFT4.Gauge.CCLP.xi,X,Xi,dTheta,rho]
  ring

theorem actual_reduced_polynomial(c d qv mv x s:ℝ):
    x*angleReduced c d qv mv x s-rho c d x s*dTheta c d s*(areaN c d qv x)^2=
      -rho c d x s*angleM c d x s*radial c d qv mv x:=by
  simp only [angleReduced,angleM,shapeF,areaN,radial,rho,dTheta,X,Xi]
  ring

theorem original_horizon_angular_identity {c d qv mv x s:ℝ}(xp:0<x)
    (root:radial c d qv mv x=0):
    angularA c d mv qv x s*angularB c d mv qv x s-s*(1-s)*(angularC c d mv qv x s)^2=
      (rho c d x s)^3*dTheta c d s*(areaN c d qv x)^2/x:=by
  rw [actual_rankone_reduce]
  have H:=actual_reduced_polynomial c d qv mv x s
  rw [root,mul_zero] at H
  have H0:=sub_eq_zero.mp H
  field_simp [xp.ne']
  linear_combination (rho c d x s)^2*H0

#print axioms actual_rankone_reduce
#print axioms actual_reduced_polynomial
#print axioms original_horizon_angular_identity
end AdS5CFT4.Gauge.CCLPTwoFixed
