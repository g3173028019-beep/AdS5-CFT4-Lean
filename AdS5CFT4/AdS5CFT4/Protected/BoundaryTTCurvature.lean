import AdS5CFT4.Protected.BoundaryTTRiemann

/-! Actual Ricci and Weyl norm contractions of boundary TT geometry. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryTT
open Real Matrix Finset
open scoped BigOperators

def Ric(p d:ℝ)(i j:I):ℝ:=∑k:I,curvature p d k i j k
def RicDiag(p d:ℝ)(i:I):ℝ:=![0,-p^2/2,-d/2,d/2] i
theorem actual_Ricci(p d:ℝ)(i j:I):Ric p d i j=δ i j*RicDiag p d i:=by
  unfold Ric;simp_rw [actual_Riemann]
  fin_cases i <;>fin_cases j <;>norm_num [δ,RicDiag,wedge,expectedRiemann,K12,K13,K23,Fin.sum_univ_succ] <;>ring

def scalar(p d:ℝ):ℝ:=∑i:I,Ric p d i i
lemma actual_scalar(p d:ℝ):scalar p d= -p^2/2:=by
  unfold scalar;simp_rw [actual_Ricci];norm_num [δ,RicDiag,Fin.sum_univ_succ];ring

def Weyl(p d:ℝ)(i j k l:I):ℝ:=curvature p d i j k l-
    (δ i l*Ric p d j k+δ j k*Ric p d i l-δ i k*Ric p d j l-δ j l*Ric p d i k)/2+
    scalar p d/6*(δ i l*δ j k-δ i k*δ j l)
def WeylNorm(p d:ℝ):ℝ:=∑i:I,∑j:I,∑k:I,∑l:I,(Weyl p d i j k l)^2
set_option maxHeartbeats 2000000 in
theorem actual_Weyl_norm(p d:ℝ):WeylNorm p d=d^2+p^4/3:=by
  unfold WeylNorm Weyl
  simp_rw [actual_Riemann,actual_Ricci,actual_scalar]
  norm_num [δ,RicDiag,wedge,expectedRiemann,K12,K13,K23,Fin.sum_univ_succ]
  ring

/-- Exact Euclidean local EH plus Weyl² action in this
nonlinear TT completion. M is M₄², not square root mass.
The determinant was independently proved one. -/
def boundaryLocal(M b p d:ℝ):ℝ:= -(M/2)*scalar p d+(b/2)*WeylNorm p d

theorem actual_boundary_local(M b p d:ℝ):boundaryLocal M b p d=M*p^2/4+b*d^2/2+b*p^4/6:=by
  rw [boundaryLocal,actual_scalar,actual_Weyl_norm];ring
lemma actual_TT_quadratic(M b p d t:ℝ):boundaryLocal M b (t*p) (t*d)=
    t^2*(M*p^2/4+b*d^2/2)+t^4*b*p^4/6:=by rw [actual_boundary_local];ring
#print axioms actual_Riemann
#print axioms actual_Ricci
#print axioms actual_Weyl_norm
#print axioms actual_TT_quadratic
end AdS5CFT4.Protected.BoundaryTT
