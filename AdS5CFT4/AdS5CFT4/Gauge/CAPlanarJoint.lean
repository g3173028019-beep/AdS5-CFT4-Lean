import AdS5CFT4.Gauge.CAPlanarNull
import AdS5CFT4.Gauge.CAPlanarClock
/-! Past-past null joint term in the standard Lorentzian action.
The null-normal product is calculated from the original physical metric,
with affine normalization α>0 kept arbitrary until adding the null
counterterm. -/
noncomputable section
namespace AdS5CFT4.Gauge.CAPlanar
open Real
open AdS5CFT4.Moduli.Black

def jointRaw (L H G α r:ℝ):ℝ:=
  sectionArea L r/(8*π*G)*log |nullPair L r (F L H r) α (-1) 1/2|

def joint (L H G α r:ℝ):ℝ:= -r^3/(8*π*G*L^3)*log (-F L H r/α^2)

def jointRate (L H G α r:ℝ):ℝ:=
  r^2/(16*π*G*L^3)*(3*F L H r*log (-F L H r/α^2)+r*FD L H r)

theorem actual_null_joint {L H G α r:ℝ}(Lp:0<L)(rp:0<r)(rh:r<H)(αp:0<α):
    jointRaw L H G α r=joint L H G α r:=by
  have fn:=f_inside Lp rp rh
  rw [jointRaw,area_readout Lp rp,(actual_null_pair (L:=L) (r:=r) (α:=α) fn.ne).2.2]
  have E:(2*α^2/F L H r)/2=α^2/F L H r:=by ring
  rw [E,abs_of_neg (div_neg_of_pos_of_neg (by positivity) fn)]
  rw [show -(α^2/F L H r)=(-F L H r/α^2)⁻¹ by field_simp [fn.ne,αp.ne'],log_inv]
  unfold joint
  ring

theorem actual_joint_radial {L H G α r:ℝ}(Lp:0<L)(rp:0<r)(rh:r<H)(αp:0<α):
    HasDerivAt (joint L H G α)
      (-r^2/(8*π*G*L^3)*(3*log (-F L H r/α^2)+r*FD L H r/F L H r)) r:=by
  have fn:=f_inside Lp rp rh
  have A:=((hasDerivAt_id' r).fun_pow 3).neg.div_const (8*π*G*L^3)
  have B:=((lapse_derivative L H rp).neg.div_const (α^2)).log (by
    exact div_ne_zero (neg_ne_zero.mpr fn.ne) (pow_ne_zero _ αp.ne'))
  apply (A.mul B).congr_deriv
  simp only [Pi.neg_apply,F,FD]
  field_simp [αp.ne',fn.ne]
  ring

theorem actual_joint_rate {L H G α r t:ℝ}(Lp:0<L)(rp:0<r)(rh:r<H)(αp:0<α)
    {M:ℝ→ℝ}(M0:M t=r)(hm:HasDerivAt M (-F L H r/2) t):
    HasDerivAt (fun τ=>joint L H G α (M τ)) (jointRate L H G α r) t:=by
  have C:=actual_joint_radial (G:=G) Lp rp rh αp
  rw [←M0] at C
  apply (C.comp t hm).congr_deriv
  rw [M0]
  unfold jointRate
  field_simp [(f_inside Lp rp rh).ne]
  ring

#print axioms actual_null_joint
#print axioms actual_joint_rate
end AdS5CFT4.Gauge.CAPlanar
