import AdS5CFT4.Gauge.RNSphereJTCurvature
/-! Genuine ordinary chain jets in both base coordinates.
At a local conformal chart point A,U, coordinate derivatives
of the coframe and signed connection are evaluated on the
orthonormal time and space frames. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real

def point(A U At Ax Ut Ux:ℝ):Coeff:=⟨exp (-A)*At,exp (-A)*Ax,exp (-A)*Ut,exp (-A)*Ux,exp (-U)⟩
def scaleCoeff(c:ℝ)(D:Coeff):Coeff:=⟨c*D.a0,c*D.a1,c*D.u0,c*D.u1,c*D.k⟩
def coordD(A U Aq Uq At Ax Ut Ux Atq Axq Utq Uxq:ℝ):Coeff:=
  ⟨exp (-A)*(Atq-Aq*At),exp (-A)*(Axq-Aq*Ax),
    exp (-A)*(Utq-Aq*Ut),exp (-A)*(Uxq-Aq*Ux),-exp (-U)*Uq⟩

theorem point_actual(A U At Ax Ut Ux:ℝ):
    point A U At Ax Ut Ux=physicalCoeff (exp A) (exp U) At Ax Ut Ux:=by
  unfold point physicalCoeff
  rw [exp_neg,exp_neg]
  congr 1 <;>ring

theorem actual_slot_jet {A B:ℝ→ℝ}{q a b:ℝ}
    (DA:HasDerivAt A a q)(DB:HasDerivAt B b q):
    HasDerivAt (fun q=>exp (-A q)*B q) (exp (-A q)*(b-a*B q)) q:=by
  apply ((DA.neg.exp).mul DB).congr_deriv
  simp only [Pi.neg_apply]
  ring

theorem actual_inv_radius_jet {U:ℝ→ℝ}{q u:ℝ}(DU:HasDerivAt U u q):
    HasDerivAt (fun q=>exp (-U q)) (-exp (-U q)*u) q:=by
  apply DU.neg.exp |>.congr_deriv
  simp only [Pi.neg_apply]
  ring

theorem actual_coordinate_jets {A U At Ax Ut Ux:ℝ→ℝ}{q aq uq atq axq utq uxq:ℝ}
    (DA:HasDerivAt A aq q)(DU:HasDerivAt U uq q)
    (Dat:HasDerivAt At atq q)(Dax:HasDerivAt Ax axq q)
    (Dut:HasDerivAt Ut utq q)(Dux:HasDerivAt Ux uxq q):
    let P:=fun q=>point (A q) (U q) (At q) (Ax q) (Ut q) (Ux q)
    let D:=coordD (A q) (U q) aq uq (At q) (Ax q) (Ut q) (Ux q) atq axq utq uxq
    HasDerivAt (fun y=>(P y).a0) D.a0 q ∧
    HasDerivAt (fun y=>(P y).a1) D.a1 q ∧
    HasDerivAt (fun y=>(P y).u0) D.u0 q ∧
    HasDerivAt (fun y=>(P y).u1) D.u1 q ∧
    HasDerivAt (fun y=>(P y).k) D.k q:=
  ⟨actual_slot_jet DA Dat,actual_slot_jet DA Dax,actual_slot_jet DA Dut,
    actual_slot_jet DA Dux,actual_inv_radius_jet DU⟩

def frameD0(A U At Ax Ut Ux Att Axt Utt Uxt:ℝ):Coeff:=
  scaleCoeff (exp (-A)) (coordD A U At Ut At Ax Ut Ux Att Axt Utt Uxt)
def frameD1(A U At Ax Ut Ux Atx Axx Utx Uxx:ℝ):Coeff:=
  scaleCoeff (exp (-A)) (coordD A U Ax Ux At Ax Ut Ux Atx Axx Utx Uxx)

theorem actual_conformal_curvature(A U At Ax Ut Ux Att Axt Utt Uxt Atx Axx Utx Uxx:ℝ):
    scalar (point A U At Ax Ut Ux)
      (frameD0 A U At Ax Ut Ux Att Axt Utt Uxt)
      (frameD1 A U At Ax Ut Ux Atx Axx Utx Uxx)=
      exp (-A)^2*(2*(Att-Axx)+6*(Utt-Uxx)+12*(Ut^2-Ux^2))+6*exp (-U)^2:=by
  rw [actual_scalar]
  unfold point frameD0 frameD1 scaleCoeff coordD baseCurv lapU gradU
  ring

#print axioms point_actual
#print axioms actual_coordinate_jets
#print axioms actual_conformal_curvature
end AdS5CFT4.Gauge.RNSphereJT
