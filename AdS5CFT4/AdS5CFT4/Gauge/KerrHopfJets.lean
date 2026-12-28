import AdS5CFT4.Gauge.KerrHopfCurvature
/-! The connection derivative slots in the original curvature
are bound to ordinary derivatives of actual radial functions.
No freely assigned derivative of the structure constants is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHopf
open Real
structure CoeffJet(F:ℝ→Coeff)(D:Coeff)(r:ℝ):Prop where
  A : HasDerivAt (fun s=>(F s).A) D.A r
  U : HasDerivAt (fun s=>(F s).U) D.U r
  V : HasDerivAt (fun s=>(F s).V) D.V r
  p : HasDerivAt (fun s=>(F s).p) D.p r
  q : HasDerivAt (fun s=>(F s).q) D.q r
  d : HasDerivAt (fun s=>(F s).d) D.d r
  f : HasDerivAt (fun s=>(F s).f) D.f r
theorem actual_dFrame_jet {F:ℝ→Coeff}{D:Coeff}{r:ℝ}(H:CoeffJet F D r)(k i j:Ix):
    HasDerivAt (fun s=>dFrame (F s) k i j) (dFrame D k i j) r:=by
  fin_cases k
  · exact H.A.mul_const _
  · exact hasDerivAt_const _ _
  · change HasDerivAt (fun s=>(F s).U*wedge 1 2 i j-2*(F s).p*wedge 3 4 i j+2*(F s).d*wedge 3 0 i j) _ _
    exact ((H.U.mul_const _).sub ((H.p.const_mul 2).mul_const _)).add ((H.d.const_mul 2).mul_const _)
  · exact ((H.U.mul_const _).sub ((H.p.const_mul 2).mul_const _)).add ((H.d.const_mul 2).mul_const _)
  · exact ((H.V.mul_const _).sub ((H.q.const_mul 2).mul_const _)).add (H.f.mul_const _)
theorem actual_conn_jet {F:ℝ→Coeff}{D:Coeff}{r:ℝ}(H:CoeffJet F D r)(k i j:Ix):
    HasDerivAt (fun s=>conn (F s) k i j) (conn D k i j) r:=by
  have A:HasDerivAt (fun s=>comm (F s) k i j) (comm D k i j) r:=(actual_dFrame_jet H k i j).neg
  have B:HasDerivAt (fun s=>comm (F s) i j k) (comm D i j k) r:=(actual_dFrame_jet H i j k).neg
  have C:HasDerivAt (fun s=>comm (F s) j k i) (comm D j k i) r:=(actual_dFrame_jet H j k i).neg
  exact ((A.sub (B.const_mul (sign k*sign i))).add (C.const_mul (sign k*sign j))).div_const 2
def actualFrame(A U V a A1 U1 V1 b:ℝ→ℝ)(s:ℝ):Coeff:=
  ⟨A1 s,U1 s,V1 s,exp (-V s),exp (V s-2*U s),a s*exp (-A s),exp (V s-A s)*b s⟩
theorem physical_binding(A U V a A1 U1 V1 b:ℝ→ℝ)(s:ℝ):
    physicalCoeff (exp (A s)) (exp (U s)) (exp (V s)) (a s) (A1 s) (U1 s) (V1 s) (b s)=
      actualFrame A U V a A1 U1 V1 b s:=by
  have Q:exp (V s)/(exp (U s))^2=exp (V s-2*U s):=by
    rw [←Real.exp_natCast_mul,←Real.exp_sub]
    norm_num
  simp [physicalCoeff,actualFrame,Q,Real.exp_neg,Real.exp_sub,div_eq_mul_inv] <;>ring
def actualD(A U V a A1 U1 V1 b:ℝ→ℝ)(s A2 U2 V2 b1:ℝ):Coeff:=
  ⟨A2,U2,V2,exp (-V s)*(-V1 s),exp (V s-2*U s)*(V1 s-2*U1 s),
    b s*exp (-A s)+a s*(exp (-A s)*(-A1 s)),
    exp (V s-A s)*(V1 s-A1 s)*b s+exp (V s-A s)*b1⟩
theorem physical_coeff_jet {A U V a A1 U1 V1 b:ℝ→ℝ}{r A2 U2 V2 b1:ℝ}
    (DA:HasDerivAt A (A1 r) r)(DU:HasDerivAt U (U1 r) r)(DV:HasDerivAt V (V1 r) r)(Dg:HasDerivAt a (b r) r)
    (DA1:HasDerivAt A1 A2 r)(DU1:HasDerivAt U1 U2 r)(DV1:HasDerivAt V1 V2 r)(Db:HasDerivAt b b1 r):
    CoeffJet (actualFrame A U V a A1 U1 V1 b) (actualD A U V a A1 U1 V1 b r A2 U2 V2 b1) r:=by
  refine ⟨DA1,DU1,DV1,DV.neg.exp,(DV.sub (DU.const_mul 2)).exp,?_,?_⟩
  · exact Dg.mul DA.neg.exp
  · exact (DV.sub DA).exp.mul Db
theorem actual_scalar_radial {A U V a A1 U1 V1 b:ℝ→ℝ}{r A2 U2 V2 b1:ℝ}
    (DA:HasDerivAt A (A1 r) r)(DU:HasDerivAt U (U1 r) r)(DV:HasDerivAt V (V1 r) r)(Dg:HasDerivAt a (b r) r)
    (DA1:HasDerivAt A1 A2 r)(DU1:HasDerivAt U1 U2 r)(DV1:HasDerivAt V1 V2 r)(Db:HasDerivAt b b1 r):
    scalar (actualFrame A U V a A1 U1 V1 b r) (actualD A U V a A1 U1 V1 b r A2 U2 V2 b1)=
    -2*A2-2*(A1 r)^2-4*U2-4*A1 r*U1 r-2*V2-2*A1 r*V1 r-
      6*(U1 r)^2-4*U1 r*V1 r-2*(V1 r)^2+
      (exp (V r-A r)*b r)^2/2+8*exp (-2*U r)-2*(exp (V r-2*U r))^2:=by
  rw [actual_scalar]
  unfold scalarFormula actualFrame actualD
  simp only
  have P:exp (-V r)*exp (V r-2*U r)=exp (-2*U r):=by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [show 8*exp (-V r)*exp (V r-2*U r)=8*exp (-2*U r) by rw [mul_assoc,P]]
  ring
#print axioms actual_conn_jet
#print axioms physical_coeff_jet
#print axioms actual_scalar_radial
end AdS5CFT4.Gauge.KerrHopf
