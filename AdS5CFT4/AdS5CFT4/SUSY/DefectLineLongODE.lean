import AdS5CFT4.SUSY.DefectLineLongODEBase
/-! Optional generic analytic wrapper. The scalar conjugation and
normalized seed are independent in LongODEBase; the principal
complex-power two-jet assembly remains pending targeted receipt. -/
noncomputable section
namespace AdS5CFT4.SUSY.DefectLine
open Blocks Filter
open scoped Topology ENNReal
theorem actual_long_eigen(Δ:ℂ)(reg:Regular (2*((Δ+1)+1))){x:ℂ}(hx:InPatch x):
 reducedODE (reducedLong Δ) x=Δ*(Δ+3)*reducedLong Δ x:=by
 let h:ℂ:=Δ+1
 let p:=lp Δ
 let c:ℂ:=1/(1-Δ)
 have RX:‖x‖ₑ<p.radius:=hx.1.trans_le (gauss_radius _ _ _ reg)
 have J0:=(cpow_jet h hx.2).mul (disk_jet p RX)
 have J:=(Jet.const c x).mul J0
 have F1:=J.first.deriv
 have F2:=J.second.deriv
 change deriv (reducedLong Δ) x=_ at F1
 change deriv (deriv (reducedLong Δ)) x=_ at F2
 unfold reducedODE
 rw [F1,F2]
 simp only [zero_mul,zero_add,add_zero]
 change x^2*(1-x)*(c*((h*(h-1)*x^h/x^2)*p.sum x+2*(h*x^h/x)*(slope p).sum x+
   x^h*(slope (slope p)).sum x))+2*x*(1-x)*(c*((h*x^h/x)*p.sum x+x^h*(slope p).sum x))-
   2*(c*(x^h*p.sum x))=Δ*(Δ+3)*(c*(x^h*p.sum x))
 have E:=gauss_ode h (h+1) (2*(h+1)) reg hx.1
 change x*(1-x)*(slope (slope p)).sum x+(2*(h+1)-(h+(h+1)+1)*x)*(slope p).sum x-
   h*(h+1)*p.sum x=0 at E
 dsimp only [h]
 dsimp only [h] at E
 exact long_scalar_conjugation Δ x c (x^(Δ+1)) (p.sum x) ((slope p).sum x)
    ((slope (slope p)).sum x) (Complex.slitPlane_ne_zero hx.2) E

theorem actual_physical_long(Δ:ℝ)(h:1<Δ){x:ℂ}(hx:InPatch x):
 reducedODE (reducedLong (Δ:ℂ)) x=(Δ:ℂ)*((Δ:ℂ)+3)*reducedLong (Δ:ℂ) x:=
 actual_long_eigen (Δ:ℂ) (regular_long h) hx


#print axioms actual_long_eigen
#print axioms actual_physical_long
end AdS5CFT4.SUSY.DefectLine
