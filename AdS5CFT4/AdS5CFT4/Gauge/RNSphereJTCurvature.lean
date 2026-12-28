import AdS5CFT4.Gauge.RNSphereJTCurvatureRows01
import AdS5CFT4.Gauge.RNSphereJTCurvatureRows23
import AdS5CFT4.Gauge.RNSphereJTCurvatureRow4
/-! Direct signed Koszul connection and ordered curvature planes
for the actual round S³ coframe and two-variable conformal base.
The t and x derivative coefficients are separately retained. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real Finset
open KerrHopf (wedge)
open scoped BigOperators

theorem actual_scalar(C D0 D1:Coeff):
    scalar C D0 D1=baseCurv C D0 D1+6*C.k^2-6*lapU C D0 D1-12*gradU C:=by
  unfold scalar
  rw [show (∑a:Ix,∑b:Ix,sign b*ordered C D0 D1 a b)=
    (∑b:Ix,sign b*ordered C D0 D1 0 b)+(∑b:Ix,sign b*ordered C D0 D1 1 b)+
    (∑b:Ix,sign b*ordered C D0 D1 2 b)+(∑b:Ix,sign b*ordered C D0 D1 3 b)+
    (∑b:Ix,sign b*ordered C D0 D1 4 b) by simp [Fin.sum_univ_succ];ring]
  rw [row0,row1,row2,row3,row4]
  unfold baseCurv lapU gradU
  ring

/-- Restrict the same genuine original connection to its two base
directions. The independent base curvature is the actual 2d
orthonormal Ricci scalar, not a label fitted from the 5d expression. -/
def baseOrdered(C D0 D1:Coeff)(a b:Ix):ℝ:=
  dConn D0 D1 a a b b-dConn D0 D1 b a a b+
    ∑j:Fin 2,(conn C (Fin.castLE (by decide:2≤5) j) b b*
      conn C a a (Fin.castLE (by decide:2≤5) j)-
      conn C (Fin.castLE (by decide:2≤5) j) a b*
      conn C a b (Fin.castLE (by decide:2≤5) j)-
      comm C (Fin.castLE (by decide:2≤5) j) a b*
      conn C a (Fin.castLE (by decide:2≤5) j) b)

theorem actual_baseCurv(C D0 D1:Coeff):
    -baseOrdered C D0 D1 1 0+baseOrdered C D0 D1 0 1=baseCurv C D0 D1:=by
  norm_num [baseOrdered,dConn,conn,comm,dFrame,wedge,sign,Fin.sum_univ_two,baseCurv]
  ring

#print axioms actual_scalar
#print axioms actual_baseCurv
end AdS5CFT4.Gauge.RNSphereJT
