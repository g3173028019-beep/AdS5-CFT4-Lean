import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
theorem ncMetricEliminate (n a b c d e f:ℂ)(hn:n≠0)
 (A1:5*a-2*n*b+5*n*c-2*d=0)
 (A2:a-n*b+3*n*c-2*e=0)
 (A3:b-5*c-n*d+5*n*e-5*n*f=0)
 (B1:50*n*a-13*n^2*b+6*b+40*n^2*c-18*n*d+16*n*e=0)
 (B2:6*n*a-3*n^2*b-b+10*n^2*c+8*c-9*n*e+8*n*f=0):
 (3*n^2+13)*b= -25*n*a ∧ n*(3*n^2+13)*c= -(6*n^2+1)*a ∧
 2*(3*n^2+13)*d=(35*n^2+60)*a ∧ (3*n^2+13)*e=5*(n^2+1)*a ∧
 2*n^2*(3*n^2+13)*f=(3*n^4+2)*a:=by
 have P:13*n*a+(6-3*n^2)*b+19*n^2*c=0:=by linear_combination B1-9*n*A1+8*n*A2
 have Q:5*n*a+(2-3*n^2)*b+15*n^2*c=0:=by linear_combination (10/3:ℂ)*B2+(16/3:ℂ)*A3-(8/3:ℂ)*n*A1-(5/3:ℂ)*n*A2
 have Rb:2*n*a+b+n^2*c=0:=by linear_combination (1/4:ℂ)*(P-Q)
 have J:n*((6*n^2+1)*a+n*(3*n^2+13)*c)=0:=by linear_combination Q-(2-3*n^2)*Rb
 have Z: (6*n^2+1)*a+n*(3*n^2+13)*c=0:=(mul_eq_zero.mp J).resolve_left hn
 have C: n*(3*n^2+13)*c= -(6*n^2+1)*a:=by linear_combination Z
 have B: (3*n^2+13)*b= -25*n*a:=by linear_combination (3*n^2+13)*Rb-n*Z
 have D:2*(3*n^2+13)*d=(35*n^2+60)*a:=by linear_combination -(3*n^2+13)*A1-2*n*B+5*C
 have E:(3*n^2+13)*e=5*(n^2+1)*a:=by linear_combination -(1/2:ℂ)*(3*n^2+13)*A2-(1/2:ℂ)*n*B+(3/2:ℂ)*C
 have F:2*n^2*(3*n^2+13)*f=(3*n^4+2)*a:=by linear_combination -(2/5:ℂ)*n*(3*n^2+13)*A3+(2/5:ℂ)*n*B-2*C-(1/5:ℂ)*n^2*D+2*n^2*E
 exact ⟨B,C,D,E,F⟩
#print axioms ncMetricEliminate
end AdS5CFT4.Protected.TwoLoopBPS
