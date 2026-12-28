import AdS5CFT4.Gauge.RNSphereJTCurvatureOps
/-! Direct signed Koszul connection and ordered curvature planes
for the actual round S³ coframe and two-variable conformal base.
The t and x derivative coefficients are separately retained. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real Finset
open KerrHopf (wedge)
open scoped BigOperators

theorem row0(C D0 D1:Coeff):
    (∑b:Ix,sign b*ordered C D0 D1 0 b)=
    C.a0^2-C.a1^2-3*C.a1*C.u1+3*C.u0^2+D0.a0-D1.a1+3*D0.u0:=by
  norm_num [ordered,dConn,conn,comm,dFrame,wedge,sign,Fin.sum_univ_succ]
  ring
theorem row1(C D0 D1:Coeff):
    (∑b:Ix,sign b*ordered C D0 D1 1 b)=
    C.a0^2+3*C.a0*C.u0-C.a1^2-3*C.u1^2+D0.a0-D1.a1-3*D1.u1:=by
  norm_num [ordered,dConn,conn,comm,dFrame,wedge,sign,Fin.sum_univ_succ]
  ring

end AdS5CFT4.Gauge.RNSphereJT
