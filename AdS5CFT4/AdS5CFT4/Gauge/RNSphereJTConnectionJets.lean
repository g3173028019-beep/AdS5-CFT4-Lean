import AdS5CFT4.Gauge.RNSphereJTJets
/-! Actual original coordinate derivatives of the Koszul
connection, including both noncoordinate base frame directions.
Only linear coframe slots are used; no componentwise curvature
guess or static interpolation. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real
open KerrHopf (wedge)

theorem dframe_jet {P:ℝ→Coeff}{q:ℝ}{D:Coeff}
    (A0:HasDerivAt (fun q=>(P q).a0) D.a0 q)
    (A1:HasDerivAt (fun q=>(P q).a1) D.a1 q)
    (U0:HasDerivAt (fun q=>(P q).u0) D.u0 q)
    (U1:HasDerivAt (fun q=>(P q).u1) D.u1 q)
    (K:HasDerivAt (fun q=>(P q).k) D.k q)(k i j:Ix):
    HasDerivAt (fun q=>dFrame (P q) k i j) (dFrame D k i j) q:=by
  fin_cases k
  · exact A1.mul_const (wedge 1 0 i j)
  · exact A0.mul_const (wedge 0 1 i j)
  · unfold dFrame
    exact (((U0.mul_const (wedge 0 2 i j)).add (U1.mul_const (wedge 1 2 i j))).sub
      ((K.const_mul 2).mul_const (wedge 3 4 i j)))
  · unfold dFrame
    exact (((U0.mul_const (wedge 0 3 i j)).add (U1.mul_const (wedge 1 3 i j))).sub
      ((K.const_mul 2).mul_const (wedge 4 2 i j)))
  · unfold dFrame
    exact (((U0.mul_const (wedge 0 4 i j)).add (U1.mul_const (wedge 1 4 i j))).sub
      ((K.const_mul 2).mul_const (wedge 2 3 i j)))

theorem connection_jet {P:ℝ→Coeff}{q:ℝ}{D:Coeff}
    (A0:HasDerivAt (fun q=>(P q).a0) D.a0 q)
    (A1:HasDerivAt (fun q=>(P q).a1) D.a1 q)
    (U0:HasDerivAt (fun q=>(P q).u0) D.u0 q)
    (U1:HasDerivAt (fun q=>(P q).u1) D.u1 q)
    (K:HasDerivAt (fun q=>(P q).k) D.k q)(k i j:Ix):
    HasDerivAt (fun q=>conn (P q) k i j) (conn D k i j) q:=by
  have C (a b c:Ix):HasDerivAt (fun q=>comm (P q) a b c) (comm D a b c) q:=
    (dframe_jet A0 A1 U0 U1 K a b c).neg
  unfold conn
  exact (((C k i j).sub ((C i j k).const_mul (sign k*sign i))).add
    ((C j k i).const_mul (sign k*sign j))).div_const 2

theorem dframe_scale(c:ℝ)(D:Coeff)(k i j:Ix):
    dFrame (scaleCoeff c D) k i j=c*dFrame D k i j:=by
  fin_cases k <;>simp [dFrame,scaleCoeff] <;>ring

theorem connection_scale(c:ℝ)(D:Coeff)(k i j:Ix):
    conn (scaleCoeff c D) k i j=c*conn D k i j:=by
  unfold conn comm
  simp_rw [dframe_scale]
  ring

theorem actual_directional_connection {A U At Ax Ut Ux:ℝ→ℝ}{q aq uq atq axq utq uxq:ℝ}
    (DA:HasDerivAt A aq q)(DU:HasDerivAt U uq q)
    (Dat:HasDerivAt At atq q)(Dax:HasDerivAt Ax axq q)
    (Dut:HasDerivAt Ut utq q)(Dux:HasDerivAt Ux uxq q)(k i j:Ix):
    exp (-A q)*deriv (fun q=>conn (point (A q) (U q) (At q) (Ax q) (Ut q) (Ux q)) k i j) q=
      conn (scaleCoeff (exp (-A q))
        (coordD (A q) (U q) aq uq (At q) (Ax q) (Ut q) (Ux q) atq axq utq uxq)) k i j:=by
  obtain ⟨J0,J1,J2,J3,J4⟩:=actual_coordinate_jets DA DU Dat Dax Dut Dux
  rw [(connection_jet J0 J1 J2 J3 J4 k i j).deriv,connection_scale]

#print axioms connection_jet
#print axioms actual_directional_connection
end AdS5CFT4.Gauge.RNSphereJT
