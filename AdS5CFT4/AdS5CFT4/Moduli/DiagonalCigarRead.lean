import AdS5CFT4.Moduli.DiagonalRadialRicci
/-! Common one-cigar three-flat-direction diagonal metric geometry.
The first of the flat directions has constant factor σ (−1 for
Lorentzian spatial soliton, +1 for Euclidean cigar). No assumption on
the radial lapse k or its two jets, aside from nondegeneracy. The
Ricci coefficients use the generic sparse coordinate identity above. -/
noncomputable section
namespace AdS5CFT4.Moduli.DiagonalRadial
open AdS5CFT4.SUSY.SpatialSoliton (Ix rd Γ DΓ Ric gDiag dgDiag ddgDiag baseR flatR)
open scoped BigOperators

def cigarG(s L r k:ℝ)(i:Ix):ℝ:=![s*r^2/L^2,r^2/L^2,r^2/L^2,k,1/k] i
def cigarD(s L r k kp:ℝ)(i:Ix):ℝ:=![2*s*r/L^2,2*r/L^2,2*r/L^2,kp,-kp/k^2] i
def cigarDD(s L r k kp kpp:ℝ)(i:Ix):ℝ:=
  ![2*s/L^2,2/L^2,2/L^2,kpp,2*kp^2/k^3-kpp/k^2] i

theorem original_lorentz_metric (L r k kp kpp:ℝ):
    cigarG (-1) L r k=gDiag L r k ∧
    cigarD (-1) L r k kp=dgDiag L r k kp ∧
    cigarDD (-1) L r k kp kpp=ddgDiag L r k kp kpp:=by
  constructor
  · funext i;fin_cases i <;> simp [cigarG,gDiag]
  constructor
  · funext i;fin_cases i <;> simp [cigarD,dgDiag] <;>ring
  · funext i;fin_cases i <;> simp [cigarDD,ddgDiag]

theorem cigarG_nonzero {s L r k:ℝ}(hs:s≠0)(lp:0<L)(rp:0<r)(kp:0<k)(i:Ix):
    cigarG s L r k i≠0:=by
  fin_cases i <;> simp [cigarG,hs,lp.ne',rp.ne',kp.ne',pow_ne_zero]

theorem cigar_q_trace {s L r k:ℝ}(hs:s≠0)(lp:0<L)(rp:0<r)(kh:0<k)(kp:ℝ):
    ∑a:Ix,q (cigarG s L r k) (cigarD s L r k kp) a=3/r:=by
  norm_num [Fin.sum_univ_succ,q,cigarG,cigarD]
  field_simp [hs,lp.ne',rp.ne',kh.ne']
  <;> ring

theorem cigar_qd_trace {s L r k:ℝ}(hs:s≠0)(lp:0<L)(rp:0<r)(kh:0<k)(kp kpp:ℝ):
    ∑a:Ix,qd (cigarG s L r k) (cigarD s L r k kp) (cigarDD s L r k kp kpp) a= -3/r^2:=by
  norm_num [Fin.sum_univ_succ,qd,cigarG,cigarD,cigarDD]
  field_simp [hs,lp.ne',rp.ne',kh.ne']
  <;> ring

theorem cigar_q2_trace {s L r k:ℝ}(hs:s≠0)(lp:0<L)(rp:0<r)(kh:0<k)(kp:ℝ):
    ∑a:Ix,(q (cigarG s L r k) (cigarD s L r k kp) a)^2=
      3/r^2+kp^2/(2*k^2):=by
  norm_num [Fin.sum_univ_succ,q,cigarG,cigarD]
  field_simp [hs,lp.ne',rp.ne',kh.ne']
  <;> ring

/-- All coordinates, both signatures, actual Ricci contractions. -/
theorem cigar_read {s L r k:ℝ}(hs:s≠0)(lp:0<L)(rp:0<r)(kh:0<k)
    (kp kpp:ℝ)(b c:Ix):
    Ric (cigarG s L r k) (cigarD s L r k kp) (cigarDD s L r k kp kpp) b c=
      if b=c then cigarG s L r k b*(if b=3∨b=4 then baseR r kp kpp else flatR r k kp)
      else 0:=by
  rw [diagonal_ricci,cigar_q_trace hs lp rp kh,cigar_qd_trace hs lp rp kh,
    cigar_q2_trace hs lp rp kh]
  by_cases e:b=c
  · subst c
    fin_cases b <;>
      norm_num [rd,q,qd,p,pd,cigarG,cigarD,cigarDD,baseR,flatR] <;>
      field_simp [hs,lp.ne',rp.ne',kh.ne'] <;>ring
  · have h:¬ (b=rd ∧ c=rd):=fun h=>e (h.1.trans h.2.symm)
    simp [h,e]

/-- Recovered common mathematical lemma for the existing SUSY metric.
It does not require either the neutral or R-charged lapse. -/
theorem lorentz_cigar_read {L r k:ℝ}(lp:0<L)(rp:0<r)(kh:0<k)(kp kpp:ℝ)(b c:Ix):
    Ric (gDiag L r k) (dgDiag L r k kp) (ddgDiag L r k kp kpp) b c=
      if b=c then gDiag L r k b*(if b=3∨b=4 then baseR r kp kpp else flatR r k kp)
      else 0:=by
  have h:=cigar_read (show (-1:ℝ)≠0 by norm_num) lp rp kh kp kpp b c
  rw [(original_lorentz_metric L r k kp kpp).1,(original_lorentz_metric L r k kp kpp).2.1,
    (original_lorentz_metric L r k kp kpp).2.2] at h
  exact h

#print axioms cigar_read
#print axioms lorentz_cigar_read
end AdS5CFT4.Moduli.DiagonalRadial
