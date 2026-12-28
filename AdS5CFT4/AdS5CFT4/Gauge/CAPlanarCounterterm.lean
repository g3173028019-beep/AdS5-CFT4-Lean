import AdS5CFT4.Gauge.CAPlanarJoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Null reparametrization counterterm, standard gravitational action
input ∫√γ Θ log(ℓ_ct|Θ|) dλ / (8πG).
Actual affine k^r=α and Θ=3α/r were verified in CAPlanarNull.
Two moving past null boundaries; the future and UV endpoint pieces
are time-independent under the chosen eternal fixed-cutoff clock. -/
noncomputable section
namespace AdS5CFT4.Gauge.CAPlanar
open Real Set MeasureTheory
open scoped Topology Interval
def nullCTIntegrand(L α ℓ r:ℝ):ℝ:=3*r^2/L^3*log (3*α*ℓ/r)
def nullCTPrimitive(L α ℓ r:ℝ):ℝ:=r^3/L^3*(log (3*α*ℓ/r)+1/3)
def nullCT (L G α ℓ r:ℝ):ℝ:= -nullCTPrimitive L α ℓ r/(4*π*G)
def ctRate (L H G α ℓ r:ℝ):ℝ:=3*r^2*F L H r/(8*π*G*L^3)*log (3*α*ℓ/r)

theorem actual_CT_integrand {L r α ℓ:ℝ}(Lp:0<L)(rp:0<r)(αp:0<α)(ℓp:0<ℓ):
    sectionArea L r*(3*α/r)*log (ℓ*(3*α/r))/α=nullCTIntegrand L α ℓ r:=by
  rw [area_readout Lp rp]
  unfold nullCTIntegrand
  rw [show ℓ*(3*α/r)=3*α*ℓ/r by ring]
  field_simp [Lp.ne',rp.ne',αp.ne']

theorem actual_CT_primitive {L r α ℓ:ℝ}(rp:0<r)(αp:0<α)(ℓp:0<ℓ):
    HasDerivAt (nullCTPrimitive L α ℓ) (nullCTIntegrand L α ℓ r) r:=by
  have A:=((hasDerivAt_id' r).fun_pow 3).div_const (L^3)
  have B:=((hasDerivAt_const r (3*α*ℓ)).div (hasDerivAt_id' r) rp.ne').log (by change 3*α*ℓ/r≠0; positivity)
  apply (A.mul (B.add_const (1/3))).congr_deriv
  unfold nullCTIntegrand
  simp only [Pi.div_apply]
  field_simp [rp.ne',αp.ne',ℓp.ne']
  ring

theorem actual_CT_two_past {L G α ℓ m U:ℝ}(mp:0<m)(mU:m≤U)(αp:0<α)(ℓp:0<ℓ):
    (∫r in m..U,nullCTIntegrand L α ℓ r)/(4*π*G)=
      nullCTPrimitive L α ℓ U/(4*π*G)+nullCT L G α ℓ m:=by
  have I:IntervalIntegrable (nullCTIntegrand L α ℓ) volume m U:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le mU]
    intro r hr
    have rp:0<r:=mp.trans_le hr.1
    unfold nullCTIntegrand
    have A:ContinuousAt (fun s:ℝ=>3*s^2/L^3) r:=((continuousAt_id.pow 2).const_mul 3).div_const _
    have B:ContinuousAt (fun s:ℝ=>log (3*α*ℓ/s)) r:=
      (continuousAt_const.div continuousAt_id rp.ne').log (by change 3*α*ℓ/r≠0; positivity)
    exact (A.mul B).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr=>actual_CT_primitive (L:=L)
    (mp.trans_le ((uIcc_of_le mU ▸ hr).1)) αp ℓp) I]
  unfold nullCT
  ring

theorem actual_CT_rate {L H G α ℓ r t:ℝ}(Lp:0<L)(rp:0<r)(rh:r<H)(αp:0<α)(ℓp:0<ℓ)
    {M:ℝ→ℝ}(M0:M t=r)(hm:HasDerivAt M (-F L H r/2) t):
    HasDerivAt (fun τ=>nullCT L G α ℓ (M τ)) (ctRate L H G α ℓ r) t:=by
  have P:=actual_CT_primitive (L:=L) rp αp ℓp
  rw [←M0] at P
  apply (((P.neg.div_const (4*π*G)).comp t hm)).congr_deriv
  rw [M0]
  unfold nullCTIntegrand ctRate
  ring

#print axioms actual_CT_integrand
#print axioms actual_CT_two_past
#print axioms actual_CT_rate
end AdS5CFT4.Gauge.CAPlanar
