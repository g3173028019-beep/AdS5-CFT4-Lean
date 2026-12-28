import AdS5CFT4.Gauge.KerrHopfFrame
/-! Original Lorentz orthonormal Koszul connection and curvature
contractions for the Hopf ansatz. The scalar is evaluated from
all 25 ordered curvature planes, including the electric/time
components and the non-coordinate bracket term. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHopf
open Real Finset
open scoped BigOperators
def sign(i:Ix):ℝ:=if i=0 then -1 else 1
def comm(C:Coeff)(k i j:Ix):ℝ:= -dFrame C k i j
def conn(C:Coeff)(k i j:Ix):ℝ:=
  (comm C k i j-sign k*sign i*comm C i j k+sign k*sign j*comm C j k i)/2
def derivConn(D:Coeff)(a k i j:Ix):ℝ:=if a=1 then conn D k i j else 0
def orderedCurv(C D:Coeff)(a b:Ix):ℝ:=
  derivConn D a a b b-derivConn D b a a b+
  ∑j:Ix,(conn C j b b*conn C a a j-conn C j a b*conn C a b j-comm C j a b*conn C a j b)
def scalar(C D:Coeff):ℝ:=∑a:Ix,∑b:Ix,sign b*orderedCurv C D a b
def scalarFormula(C D:Coeff):ℝ:=
  -2*D.A-4*D.U-2*D.V-2*C.A^2-4*C.A*C.U-2*C.A*C.V-
    6*C.U^2-4*C.U*C.V-2*C.V^2+C.f^2/2+8*C.p*C.q-2*C.q^2
private theorem row0(C D:Coeff):
    (∑b:Ix,sign b*orderedCurv C D 0 b)=-C.A^2-2*C.A*C.U-C.A*C.V-D.A+C.f^2/2:=by
  norm_num [orderedCurv,derivConn,conn,comm,dFrame,sign,wedge,Fin.sum_univ_succ]
  ring
private theorem row1(C D:Coeff):
    (∑b:Ix,sign b*orderedCurv C D 1 b)=-C.A^2-D.A-2*C.U^2-2*D.U-C.V^2-D.V+C.f^2/2:=by
  norm_num [orderedCurv,derivConn,conn,comm,dFrame,sign,wedge,Fin.sum_univ_succ]
  ring
private theorem row2(C D:Coeff):
    (∑b:Ix,sign b*orderedCurv C D 2 b)=-C.A*C.U-2*C.U^2-C.U*C.V-D.U+4*C.p*C.q-2*C.q^2:=by
  norm_num [orderedCurv,derivConn,conn,comm,dFrame,sign,wedge,Fin.sum_univ_succ]
  ring
private theorem row3(C D:Coeff):
    (∑b:Ix,sign b*orderedCurv C D 3 b)=-C.A*C.U-2*C.U^2-C.U*C.V-D.U+4*C.p*C.q-2*C.q^2:=by
  norm_num [orderedCurv,derivConn,conn,comm,dFrame,sign,wedge,Fin.sum_univ_succ]
  ring
private theorem row4(C D:Coeff):
    (∑b:Ix,sign b*orderedCurv C D 4 b)=-C.A*C.V-2*C.U*C.V-C.V^2-D.V-C.f^2/2+2*C.q^2:=by
  norm_num [orderedCurv,derivConn,conn,comm,dFrame,sign,wedge,Fin.sum_univ_succ]
  ring

theorem actual_scalar(C D:Coeff):scalar C D=scalarFormula C D:=by
  unfold scalar
  rw [show (∑a:Ix,∑b:Ix,sign b*orderedCurv C D a b)=
    (∑b:Ix,sign b*orderedCurv C D 0 b)+(∑b:Ix,sign b*orderedCurv C D 1 b)+
    (∑b:Ix,sign b*orderedCurv C D 2 b)+(∑b:Ix,sign b*orderedCurv C D 3 b)+
    (∑b:Ix,sign b*orderedCurv C D 4 b) by simp [Fin.sum_univ_succ];ring]
  rw [row0,row1,row2,row3,row4]
  unfold scalarFormula
  ring
/-- Actual Koszul torsion and metric compatibility in the
original signed frame. -/
theorem torsion_free(C:Coeff)(k i j:Ix):conn C k i j-conn C k j i=comm C k i j:=by
  fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [conn,comm,dFrame,wedge,sign] <;>ring
theorem metric_compatibility(C:Coeff)(k i j:Ix):
    sign k*conn C k i j+sign j*conn C j i k=0:=by
  fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [conn,comm,dFrame,wedge,sign] <;>ring
#print axioms actual_scalar
#print axioms torsion_free
#print axioms metric_compatibility
end AdS5CFT4.Gauge.KerrHopf
