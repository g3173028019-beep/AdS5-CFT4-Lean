import AdS5CFT4.Gauge.STULongRationalBackground
/-! Exact ordinary radial first and second jets of the rational
STU longitudinal coefficients. The actual derivative labels from
the independently verified original STU polynomials are reused.
No numerical fit or symbolic derivative postulate. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real AdS5CFT4.Moduli.STU
def pd2(Q:Charge)(r:ℝ):ℝ:=2*pPoly Q r*c Q r+4*r^2*pPoly Q r*((c Q r)^2-c2 Q r)
theorem true_PD_jet{Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    HasDerivAt (PD Q) (pd2 Q r) r:=by
  unfold PD pd2
  apply ((((hasDerivAt_id r).const_mul 2).mul (P_jet rp qp)).mul (c_jet rp qp)).congr_deriv
  simp <;>ring
def dLog1(Q:Charge)(M r:ℝ):ℝ:=2/r+2*r*c Q r-DD Q M r/aPoly Q M r
def dLog2(Q:Charge)(M r:ℝ):ℝ:=
  -2/r^2+2*c Q r-4*r^2*c2 Q r-DDD Q M r/aPoly Q M r+(DD Q M r/aPoly Q M r)^2
def drat1(Q:Charge)(M r:ℝ):ℝ:=dRat Q M r*dLog1 Q M r
def drat2(Q:Charge)(M r:ℝ):ℝ:=dRat Q M r*((dLog1 Q M r)^2+dLog2 Q M r)
theorem actual_dRat_jet{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    HasDerivAt (dRat Q M) (drat1 Q M r) r:=by
  unfold dRat drat1 dLog1
  apply (((hasDerivAt_pow 2 r).mul (P_jet rp qp)).div (D_jet rp qp M) ap.ne').congr_deriv
  norm_num
  unfold dRat
  field_simp [rp.ne',ap.ne'] <;>ring
theorem actual_dlog_jet{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    HasDerivAt (dLog1 Q M) (dLog2 Q M r) r:=by
  have E:HasDerivAt (fun t:ℝ=>2/t) (-2/r^2) r:=by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv rp.ne').const_mul (2:ℝ))
  have F:=((hasDerivAt_id r).const_mul 2).mul (c_jet rp qp)
  have G:=(DD_jet rp qp M).div (D_jet rp qp M) ap.ne'
  unfold dLog1 dLog2
  apply ((E.add F).sub G).congr_deriv
  simp only [id_eq]
  field_simp [ap.ne'] <;>ring
theorem actual_drat1_jet{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    HasDerivAt (drat1 Q M) (drat2 Q M r) r:=by
  unfold drat1 drat2
  apply ((actual_dRat_jet rp qp ap).mul (actual_dlog_jet rp qp ap)).congr_deriv
  unfold drat1;ring
def physicalBGJet(Q:Charge)(M r:ℝ):BgJet where
  A1:=DD Q M r
  A2:=DDD Q M r
  D1:=drat1 Q M r
  D2:=drat2 Q M r
  C1:=PD Q r
  C2:=pd2 Q r
theorem all_rational_first_jet{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    let B:=physicalBGJet Q M r
    HasDerivAt (aPoly Q M) B.A1 r∧HasDerivAt (dRat Q M) B.D1 r∧HasDerivAt (pPoly Q) B.C1 r:=
  ⟨D_jet rp qp M,actual_dRat_jet rp qp ap,P_jet rp qp⟩
theorem all_rational_second_jet{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    HasDerivAt (fun t=>(physicalBGJet Q M t).A1) (physicalBGJet Q M r).A2 r∧
    HasDerivAt (fun t=>(physicalBGJet Q M t).D1) (physicalBGJet Q M r).D2 r∧
    HasDerivAt (fun t=>(physicalBGJet Q M t).C1) (physicalBGJet Q M r).C2 r:=
  ⟨DD_jet rp qp M,actual_drat1_jet rp qp ap,true_PD_jet rp qp⟩
def actualMatter(Q:Charge)(M r:ℝ):RadialMatter where
  L:=1
  B:=bRat Q r
  x:=xRat Q r
  Bp:=WD Q r
  xp:=fun i=>XD Q i r
  q:=fun i=> -2*sqrt (M*Q i)
theorem actual_B_jet{Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    HasDerivAt (bRat Q) (WD Q r) r:=by
  convert W_jet (L:=1) rp qp using 1
  funext r;unfold bRat W;simp
theorem actual_matter_first_jet{Q:Charge}{M r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    HasDerivAt (fun t=>(actualMatter Q M t).B) (actualMatter Q M r).Bp r∧
      ∀i:N,HasDerivAt (fun t=>(actualMatter Q M t).x i) ((actualMatter Q M r).xp i) r:=
  ⟨actual_B_jet rp qp,fun i=>X_jet rp qp i⟩
#print axioms all_rational_first_jet
#print axioms all_rational_second_jet
#print axioms actual_matter_first_jet
end AdS5CFT4.Gauge.STULongDual
