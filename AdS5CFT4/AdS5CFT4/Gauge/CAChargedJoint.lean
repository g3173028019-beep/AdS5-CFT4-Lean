import AdS5CFT4.Gauge.CAChargedBulk
import AdS5CFT4.Gauge.CAPlanarCounterterm
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Both null joints of the charged WDW region (same gravitational
joint signs, opposite radial velocities) and the optional standard
null reparametrization counterterm at fixed positive length ℓ.
Actual null pairing and transverse area are the general static
metric identities checked in CAPlanarNull; independent of charge.
No timelike singularity surface lies in the two-horizon patch.
-/
noncomputable section
namespace AdS5CFT4.Gauge.CACharged
open Real MeasureTheory Filter Set
open AdS5CFT4.Gauge.CAPlanar (sectionArea nullPair area_readout actual_null_pair nullCT nullCTPrimitive nullCTIntegrand actual_CT_primitive)
open scoped Topology

def jointRaw (L G u v a α r:ℝ):ℝ:=
  sectionArea L r/(8*π*G)*log |nullPair L r (f L u v a r) α (-1) 1/2|
def joint (L G u v a α r:ℝ):ℝ:= -r^3/(8*π*G*L^3)*log (-f L u v a r/α^2)
def jointRate (L G u v a α r:ℝ):ℝ:=
  r^2/(16*π*G*L^3)*(3*f L u v a r*log (-f L u v a r/α^2)+r*fp L u v a r)
def ctRate (L G u v a α ℓ r:ℝ):ℝ:=
  3*r^2*f L u v a r/(8*π*G*L^3)*log (3*α*ℓ/r)

theorem actual_joint {L G u v a α r:ℝ}(hL:0<L)(hu:0<u)(hr:r∈Ioo u v)
    (ha:a^2=chargeSq L u v)(hα:0<α):
    jointRaw L G u v a α r=joint L G u v a α r:=by
  have fn:f L u v a r<0:=interior_negative hL hu hr.1 hr.2 ha
  rw [jointRaw,area_readout hL (hu.trans hr.1),(actual_null_pair (L:=L) (r:=r) (α:=α) fn.ne).2.2]
  rw [show (2*α^2/f L u v a r)/2=α^2/f L u v a r by ring,
    abs_of_neg (div_neg_of_pos_of_neg (by positivity) fn)]
  rw [show -(α^2/f L u v a r)=(-f L u v a r/α^2)⁻¹ by field_simp [fn.ne,hα.ne'],log_inv]
  unfold joint
  ring

theorem joint_radial {L G u v a α r:ℝ}(hL:0<L)(hu:0<u)(hr:r∈Ioo u v)
    (ha:a^2=chargeSq L u v)(hα:0<α):
    HasDerivAt (joint L G u v a α)
      (-r^2/(8*π*G*L^3)*(3*log (-f L u v a r/α^2)+r*fp L u v a r/f L u v a r)) r:=by
  have fn:f L u v a r<0:=interior_negative hL hu hr.1 hr.2 ha
  have A:=((hasDerivAt_id' r).fun_pow 3).neg.div_const (8*π*G*L^3)
  have B:=((f_jet L u v a (hu.trans hr.1)).neg.div_const (α^2)).log
    (div_ne_zero (neg_ne_zero.mpr fn.ne) (pow_ne_zero _ hα.ne'))
  unfold joint
  apply (A.fun_mul B).congr_deriv
  simp only [Pi.neg_apply]
  field_simp [fn.ne,hα.ne']
  ring

theorem joint_time {L G u v a α r t w:ℝ}(hL:0<L)(hu:0<u)(hr:r∈Ioo u v)
    (ha:a^2=chargeSq L u v)(hα:0<α)
    {M:ℝ→ℝ}(M0:M t=r)(D:HasDerivAt M (w*f L u v a r/2) t):
    HasDerivAt (fun t=>joint L G u v a α (M t)) (-w*jointRate L G u v a α r) t:=by
  have J:=joint_radial (G:=G) hL hu hr ha hα
  rw [←M0] at J
  apply (J.comp t D).congr_deriv
  rw [M0]
  unfold jointRate
  have fn:f L u v a r≠0:=(interior_negative hL hu hr.1 hr.2 ha).ne
  field_simp [fn]
  ring

theorem ct_time {L G u v a α ℓ r t w:ℝ}(hr:0<r)(hα:0<α)(hℓ:0<ℓ)
    {M:ℝ→ℝ}(M0:M t=r)(D:HasDerivAt M (w*f L u v a r/2) t):
    HasDerivAt (fun t=>nullCT L G α ℓ (M t)) (-w*ctRate L G u v a α ℓ r) t:=by
  have J:=actual_CT_primitive (L:=L) hr hα hℓ
  rw [←M0] at J
  apply ((J.neg.div_const (4*π*G)).comp t D).congr_deriv
  rw [M0]
  unfold nullCTIntegrand ctRate
  ring

def correction (L G u v a ℓ r:ℝ):ℝ:=
  3*r^2/(16*π*G*L^3)*f L u v a r*log ((-f L u v a r)*(3*ℓ/r)^2)
def horizonJoint (L G u v a r:ℝ):ℝ:=r^3*fp L u v a r/(16*π*G*L^3)

theorem affine_independent {L G u v a α ℓ r:ℝ}(hL:0<L)(hu:0<u)(hr:r∈Ioo u v)
    (ha:a^2=chargeSq L u v)(hα:0<α)(hℓ:0<ℓ):
    jointRate L G u v a α r+ctRate L G u v a α ℓ r=
      horizonJoint L G u v a r+correction L G u v a ℓ r:=by
  have fn:f L u v a r<0:=interior_negative hL hu hr.1 hr.2 ha
  have rp:0<r:=hu.trans hr.1
  have J:log ((-f L u v a r)*(3*ℓ/r)^2)=
      log (-f L u v a r/α^2)+2*log (3*α*ℓ/r):=by
    rw [show (-f L u v a r)*(3*ℓ/r)^2=(-f L u v a r/α^2)*(3*α*ℓ/r)^2 by
      field_simp [hα.ne'] <;>ring,log_mul (by positivity [neg_pos.mpr fn]) (by positivity),log_pow]
    norm_num
  unfold correction horizonJoint jointRate ctRate
  rw [J]
  ring

theorem correction_horizon {L G u v a ℓ r:ℝ}(hr:0<r)(hℓ:0<ℓ)
    (h0:f L u v a r=0):
    Tendsto (correction L G u v a ℓ) (𝓝 r) (𝓝 0):=by
  have F0:Tendsto (f L u v a) (𝓝 r) (𝓝 0):=h0 ▸ (f_jet L u v a hr).continuousAt
  have C:ContinuousAt (fun s:ℝ=>log ((3*ℓ/s)^2)) r:=
    ((continuousAt_const.div continuousAt_id hr.ne').pow 2).log (by change (3*ℓ/r)^2≠0;positivity)
  have K:Tendsto (fun s=> (-f L u v a s)*log (-f L u v a s)) (𝓝 r) (𝓝 (0:ℝ)):=by
    simpa only [Function.comp_def,neg_zero,zero_mul] using (continuous_mul_log.continuousAt.tendsto.comp F0.neg)
  have Z:Tendsto (fun s=>f L u v a s*log ((-f L u v a s)*(3*ℓ/s)^2)) (𝓝 r) (𝓝 (0:ℝ)):=by
    have E:(fun s=>f L u v a s*log ((-f L u v a s)*(3*ℓ/s)^2))=ᶠ[𝓝 r]
      (fun s=> -((-f L u v a s)*log (-f L u v a s))+f L u v a s*log ((3*ℓ/s)^2)):=by
      filter_upwards [eventually_gt_nhds hr] with s sp
      by_cases h:f L u v a s=0
      · simp [h]
      · rw [log_mul (neg_ne_zero.mpr h) (by positivity)]
        ring
    have J:Tendsto (fun s=> -((-f L u v a s)*log (-f L u v a s))+f L u v a s*log ((3*ℓ/s)^2))
        (𝓝 r) (𝓝 (0:ℝ)):=by simpa using K.neg.add (F0.mul C.tendsto)
    exact J.congr' E.symm
  have C1:ContinuousAt (fun s:ℝ=>3*s^2/(16*π*G*L^3)) r:=by fun_prop
  have W:=C1.tendsto.mul Z
  have E:(fun s=>3*s^2/(16*π*G*L^3)*(f L u v a s*log ((-f L u v a s)*(3*ℓ/s)^2)))=correction L G u v a ℓ:=by
    funext s;unfold correction;ring
  simpa only [E,mul_zero] using W

#print axioms actual_joint
#print axioms joint_time
#print axioms ct_time
#print axioms affine_independent
#print axioms correction_horizon
end AdS5CFT4.Gauge.CACharged
