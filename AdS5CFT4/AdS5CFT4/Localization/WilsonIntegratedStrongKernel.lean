import Mathlib
/-! The leading planar strong-coupling Wilson-line two-ambient
correlator of Billò–Frau–Galvagno–Lerda arXiv:2405.10862
Eq.(5.12),(5.13), with its physical defect Ward measure
Eq.(4.9) and the source bootstrap correlator taken as inputs.
The actual nonnegative two-coordinate integrand includes its
coincidence singularity. Integrate the true angular coordinate
by a logarithmic primitive, not by the quoted final value. -/
noncomputable section
open Real Set MeasureTheory
namespace AdS5CFT4.Localization.WilsonIntegratedStrong

def angularDen(r eta:ℝ):ℝ:=1+r^2-2*r*eta
def numerator(r:ℝ):ℝ:=1-r^4+4*r^2*log r
def radial(r:ℝ):ℝ:=numerator r/(1-r^2)^2
def kernel(r eta:ℝ):ℝ:=radial r/angularDen r eta
def angleLog(r:ℝ):ℝ:=log (1+r)-log (1-r)
def h(t:ℝ):ℝ:=1-t^2+2*t*log t
theorem h_jet{t:ℝ}(T:0<t):HasDerivAt h (2*(log t+1-t)) t:=by
  have H:=((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_pow 2 t)).add
    (((hasDerivAt_id t).mul (hasDerivAt_log T.ne')).const_mul 2)
  convert H using 1
  · ext x
    simp [h,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  · simp only [id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    field_simp [T.ne']
    <;>ring
theorem h_nonneg{t:ℝ}(T:0<t)(T1:t≤1):0≤h t:=by
  have E:ContinuousOn h (Icc t 1):=by
    intro s S
    exact (h_jet (T.trans_le S.1)).continuousAt.continuousWithinAt
  have D:DifferentiableOn ℝ h (interior (Icc t 1)):=by
    intro s S
    have H:=interior_subset S
    exact (h_jet (T.trans_le H.1)).differentiableAt.differentiableWithinAt
  have A:AntitoneOn h (Icc t 1):=antitoneOn_of_deriv_nonpos (convex_Icc t 1) E D (by
    intro s S
    have H: s∈Icc t 1:=interior_subset S
    have P:=T.trans_le H.1
    rw [(h_jet P).deriv]
    linarith [log_le_sub_one_of_pos P])
  have B:=A (left_mem_Icc.mpr T1) (right_mem_Icc.mpr T1) T1
  simpa [h] using B
theorem numerator_nonneg{r:ℝ}(R:r∈Ioo (0:ℝ) 1):0≤numerator r:=by
  have H:=h_nonneg (sq_pos_of_pos R.1) (show r^2≤1 by nlinarith [R.1,R.2,sq_nonneg (r-1),mul_nonneg R.1.le (sub_nonneg.mpr R.2.le)])
  unfold h at H
  rw [log_pow] at H
  unfold numerator
  push_cast at H
  nlinarith only [H]
theorem den_pos{r eta:ℝ}(R:r∈Ioo (0:ℝ) 1)(E:eta∈Icc (-1:ℝ) 1):0<angularDen r eta:=by
  unfold angularDen
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr R.2.ne),mul_nonneg R.1.le (sub_nonneg.mpr E.2)]
theorem angular_primitive{r eta:ℝ}(R:r∈Ioo (0:ℝ) 1)(E:eta∈Icc (-1:ℝ) 1):
    HasDerivAt (fun x↦-log (angularDen r x)/(2*r)) (1/angularDen r eta) eta:=by
  have H:HasDerivAt (angularDen r) (-2*r) eta:=by
    unfold angularDen
    convert ((hasDerivAt_id eta).const_mul (-2*r)).const_add (1+r^2) using 1
    · ext x
      dsimp only [id_eq]
      ring
    · ring
  convert (H.log (den_pos R E).ne').neg.div_const (2*r) using 1
  field_simp [(den_pos R E).ne',R.1.ne']
theorem angular_integral{r:ℝ}(R:r∈Ioo (0:ℝ) 1):
    ∫eta in (-1:ℝ)..1,1/angularDen r eta=angleLog r/r:=by
  have D:∀eta∈uIcc (-1:ℝ) 1,
    HasDerivAt (fun x↦-log (angularDen r x)/(2*r)) (1/angularDen r eta) eta:=by
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    exact fun eta E↦angular_primitive R E
  have I:IntervalIntegrable (fun eta↦1/angularDen r eta) volume (-1) 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
    have C:Continuous (angularDen r):=by unfold angularDen;fun_prop
    exact continuousOn_const.div C.continuousOn (fun eta E↦(den_pos R E).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D I,angularDen,angularDen]
  rw [show 1+r^2-2*r*1=(1-r)^2 by ring,show 1+r^2-2*r*(-1)=(1+r)^2 by ring,
    log_pow,log_pow]
  unfold angleLog
  push_cast
  field_simp [R.1.ne']
  <;>ring
theorem angular_kernel{r:ℝ}(R:r∈Ioo (0:ℝ) 1):
    ∫eta in (-1:ℝ)..1,kernel r eta=radial r/r*angleLog r:=by
  have E:(fun eta↦kernel r eta)=fun eta↦radial r*(1/angularDen r eta):=by
    ext eta;unfold kernel;ring
  rw [E,intervalIntegral.integral_const_mul,angular_integral R]
  ring
theorem radial_nonneg{r:ℝ}(R:r∈Ioo (0:ℝ) 1):0≤radial r:=
  div_nonneg (numerator_nonneg R) (sq_nonneg _)
theorem angleLog_nonneg{r:ℝ}(R:r∈Ioo (0:ℝ) 1):0≤angleLog r:=by
  unfold angleLog
  exact sub_nonneg.mpr (log_le_log (by linarith [R.2]) (by linarith [R.1]))
theorem angular_readout_nonneg{r:ℝ}(R:r∈Ioo (0:ℝ) 1):
    0≤radial r/r*angleLog r:=mul_nonneg (div_nonneg (radial_nonneg R) R.1.le) (angleLog_nonneg R)
#print axioms numerator_nonneg
#print axioms angular_kernel
#print axioms angular_readout_nonneg
end AdS5CFT4.Localization.WilsonIntegratedStrong
