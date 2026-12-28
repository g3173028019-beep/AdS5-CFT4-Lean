import AdS5CFT4.Gauge.STULongPhysicalBackground
import AdS5CFT4.Gauge.STULongStaticMatter
/-! Physical unequal independent charge STU longitudinal background
in nonsingular rational coefficients (AdS units L=1). The symbols
p=Π(r²+Q_i), a=p-Mr² reduce the metric to A=a, C=p,
D_base=r²p/a, density=r p, and axion coupling Y_i=(r²+Q_i)^{-2}.
These are true identities of the original f,c,R profiles. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Set AdS5CFT4.Moduli.STU
abbrev aPoly(Q:Charge)(M r:ℝ):ℝ:=AdS5CFT4.Moduli.STU.D Q M r
abbrev pPoly(Q:Charge)(r:ℝ):ℝ:=AdS5CFT4.Moduli.STU.P Q r
abbrev bPoly(Q:Charge)(r:ℝ)(i:N):ℝ:=AdS5CFT4.Moduli.STU.B Q r i
def dRat(Q:Charge)(M r:ℝ):ℝ:=r^2*pPoly Q r/aPoly Q M r
def rhoRat(Q:Charge)(r:ℝ):ℝ:=r*pPoly Q r
def bRat(Q:Charge)(r:ℝ):ℝ:=log (pPoly Q r)/6
def xRat(Q:Charge)(r:ℝ)(i:N):ℝ:=lX Q i r
def yRat(Q:Charge)(r:ℝ)(i:N):ℝ:=1/(bPoly Q r i)^2
def uRat(Q:Charge)(r:ℝ)(i:N):ℝ:=4*bPoly Q r i/pPoly Q r
theorem actual_rational_factors(Q:Charge){r M:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):
    (rootP Q r)^4*fEF Q M 1 r=aPoly Q M r ∧
    (rootP Q r)^4*cEF Q r^2/fEF Q M 1 r=dRat Q M r∧
    (rootP Q r)^6=pPoly Q r∧(rootP Q r)^7*cEF Q r=rhoRat Q r:=by
  have R:0<rootP Q r:=root_pos Q r
  have S:=root_six rp qp
  unfold fEF cEF dRat rhoRat
  norm_num
  refine ⟨?_,?_,S,?_⟩
  · field_simp [R.ne'] <;>ring
  · field_simp [R.ne',ap.ne'] <;>exact S
  · field_simp [R.ne'] <;>exact S
theorem actual_breathing_rational(Q:Charge)(r:ℝ):
    log (rootP Q r)=bRat Q r:=by simp [rootP,bRat,Real.log_exp]
theorem actual_weights_rational(Q:Charge){r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:N):
    Y (bRat Q r) (xRat Q r i)=yRat Q r i∧
    STULongDual.U 1 (bRat Q r) (xRat Q r i)=uRat Q r i:=by
  constructor
  · unfold xRat
    rw [←actual_breathing_rational,physical_Y Q rp qp i,STUDC.gaugeWeight_value rp qp i]
    unfold yRat
    field_simp [(root_pos Q r).ne',(Bpos rp qp i).ne'] <;>ring
  · unfold STULongDual.U bRat xRat uRat lX
    rw [show -4*(log (pPoly Q r)/6)-(log (pPoly Q r)/3-log (bPoly Q r i))=
         log (bPoly Q r i)-log (pPoly Q r) by ring,
      exp_sub,exp_log (Bpos rp qp i),exp_log (Ppos rp qp)]
    norm_num;ring
def rationalBase(Q:Charge)(M r:ℝ)(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r):Base where
  A:=aPoly Q M r
  D:=dRat Q M r
  C:=pPoly Q r
  ρ:=rhoRat Q r
  Apos:=ap
  Dpos:=by unfold dRat;positivity [Ppos rp qp]
  Cpos:=Ppos rp qp
  ρpos:=by unfold rhoRat;positivity [Ppos rp qp]
  density:=by unfold dRat rhoRat;field_simp [ap.ne'] <;>ring
theorem physical_base_rational(Q:Charge)(h u:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈STUHelicalExterior.ex):
    let r:=h/u
    let M:=horizonM Q h
    let D0:=physicalBase Q h u hp qp temp hu
    D0.A=aPoly Q M r∧D0.D=dRat Q M r∧D0.C=pPoly Q r∧D0.ρ=rhoRat Q r:=by
  have rp:0<h/u:=div_pos hp hu.1
  have F:=STUHelicalExterior.physical_f_pos hp qp temp hu
  have ap:0<aPoly Q (horizonM Q h) (h/u):=by
    unfold fEF at F
    have pos:0<(1:ℝ)^2*(rootP Q (h/u))^4:=by positivity [root_pos Q (h/u)]
    exact (div_pos_iff_of_pos_right pos).mp F
  exact actual_rational_factors Q rp qp ap
-- Actual first-order separated radial coefficients after substitution.
theorem rational_radial_weights(Q:Charge)(M r:ℝ)(rp:0<r)(qp:∀i,0≤Q i)(ap:0<aPoly Q M r)(i:N):
    let F:=rationalBase Q M r rp qp ap
    F.ρ/F.D=aPoly Q M r/r∧
    F.ρ*yRat Q r i/F.D=aPoly Q M r/(r*bPoly Q r i^2)∧
    F.ρ*yRat Q r i/F.C=r/bPoly Q r i^2∧
    F.ρ*yRat Q r i/F.A=r*pPoly Q r/(aPoly Q M r*bPoly Q r i^2):=by
  dsimp [rationalBase,dRat,rhoRat,yRat]
  have P:=Ppos rp qp
  have B:=Bpos rp qp i
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [P.ne',B.ne',rp.ne',ap.ne'] <;>ring
#print axioms actual_rational_factors
#print axioms actual_weights_rational
#print axioms physical_base_rational
#print axioms rational_radial_weights
end AdS5CFT4.Gauge.STULongDual
