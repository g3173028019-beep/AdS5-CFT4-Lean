import AdS5CFT4.Gauge.GravityDressingRadial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Genuine first variation of the proper length of the original
vertical line in Poincare AdS5 with dimensionless radial metric
perturbation h_zz. The line length uses the literal square root of
g_zz; a compact positive radial interval bounds the true derivative
under the integral. This fixes the radial displacement's
normalization: moving the endpoint by −vR cancels the proper-length
first variation. No extension to an exact finite nonlinear curve.
-/
noncomputable section
namespace AdS5CFT4.Gauge.GravityDressing
open Real Set Filter MeasureTheory
open AdS5CFT4.Protected.PBH (X)
open scoped Topology Interval

def lengthDensity (L:ℝ)(h:ℝ→ℝ)(ε r:ℝ):ℝ:=L/r*sqrt (1+ε*h r)
def lineLength (L:ℝ)(h:ℝ→ℝ)(b z ε:ℝ):ℝ:=∫r in b..z,lengthDensity L h ε r

theorem actual_proper_density {L r:ℝ}(hL:0<L)(hr:0<r)(h:ℝ→ℝ)(ε:ℝ):
    sqrt ((L/r)^2*(1+ε*h r))=lengthDensity L h ε r:=by
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (show 0≤L/r by positivity)]
  rfl

theorem true_length_variation {L b z:ℝ}(hL:0<L)(hb:0<b)(hz:b≤z)
    {h:ℝ→ℝ}(C:Continuous h):
    HasDerivAt (lineLength L h b z) (L/2*(∫r in b..z,h r/r)) 0:=by
  let μ:Measure ℝ:=MeasureTheory.volume.restrict (Ioc b z)
  obtain ⟨M,B⟩:= (isCompact_Icc (a:=b) (b:=z)).exists_bound_of_continuousOn C.continuousOn
  let K:=max 1 M
  have Kpos:0<K:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have boundh (r:ℝ)(hr:r∈Icc b z):|h r|≤K:=(B r hr).trans (le_max_right _ _)
  let d:=1/(2*K)
  have dp:0<d:=by unfold d;positivity
  have arg (ε r:ℝ)(he:ε∈Ioo (-d) d)(hr:r∈Icc b z):1/2≤1+ε*h r:=by
    have E:|ε|≤d:=(abs_lt.mpr he).le
    have H:|ε*h r|≤d*K:=by rw [abs_mul]; exact mul_le_mul E (boundh r hr) (abs_nonneg _) dp.le
    have D:d*K=1/2:=by unfold d;field_simp [Kpos.ne']
    rw [D] at H
    linarith [(abs_le.mp H).1]
  let F:ℝ→ℝ→ℝ:=lengthDensity L h
  let D:ℝ→ℝ→ℝ:=fun ε r=>L/r*(h r/(2*sqrt (1+ε*h r)))
  have MF (ε:ℝ):Measurable (F ε):=by unfold F lengthDensity;fun_prop
  have MD:Measurable (D 0):=by unfold D;fun_prop
  have I:IntervalIntegrable (F 0) MeasureTheory.volume b z:=by
    apply ContinuousOn.intervalIntegrable
    intro r hr
    rw [uIcc_of_le hz] at hr
    have rp:=hb.trans_le hr.1
    unfold F lengthDensity
    simp
    exact (continuousAt_const.div continuousAt_id rp.ne').continuousWithinAt
  have derivative (ε r:ℝ)(he:ε∈Ioo (-d) d)(hr:r∈Icc b z):HasDerivAt (fun ε=>F ε r) (D ε r) ε:=by
    have H0:0<1+ε*h r:=lt_of_lt_of_le (by norm_num) (arg ε r he hr)
    unfold F D lengthDensity
    have A:=((hasDerivAt_id' ε).mul_const (h r)).const_add 1
    apply ((A.sqrt H0.ne').const_mul (L/r)).congr_deriv
    ring
  have bounded (ε r:ℝ)(he:ε∈Ioo (-d) d)(hr:r∈Icc b z):‖D ε r‖≤L/b*K:=by
    have rp:=hb.trans_le hr.1
    have root:1/2≤sqrt (1+ε*h r):=by
      apply (Real.le_sqrt (by norm_num) (le_trans (by norm_num) (arg ε r he hr))).2
      linarith [arg ε r he hr]
    unfold D
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hL,abs_of_pos rp,abs_div,
      abs_of_pos (show 0<2*sqrt (1+ε*h r) by linarith)]
    have H1:L/r≤L/b:=div_le_div_of_nonneg_left hL.le hb hr.1
    have H2:|h r|/(2*sqrt (1+ε*h r))≤K:=by
      apply (div_le_iff₀ (show 0<2*sqrt (1+ε*h r) by linarith)).2
      nlinarith [boundh r hr,mul_nonneg Kpos.le (show 0≤2*sqrt (1+ε*h r)-1 by linarith)]
    exact mul_le_mul H1 H2 (by positivity) (by positivity)
  have J:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (x₀:=0) (F:=F) (F':=D) (s:=Ioo (-d) d) (bound:=fun _=>L/b*K)
    (Ioo_mem_nhds (neg_lt_zero.mpr dp) dp)
    (Eventually.of_forall fun ε=>(MF ε).aestronglyMeasurable) I.1 MD.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ:=MeasureTheory.volume) measurableSet_Ioc] with r hr
        intro ε he
        exact bounded ε r he ⟨hr.1.le,hr.2⟩)
    (integrable_const _)
    (by filter_upwards [ae_restrict_mem (μ:=MeasureTheory.volume) measurableSet_Ioc] with r hr
        intro ε he
        exact derivative ε r he ⟨hr.1.le,hr.2⟩)
  unfold lineLength
  simp_rw [intervalIntegral.integral_of_le hz]
  change HasDerivAt (fun ε=>∫r,F ε r ∂μ) (L/2*(∫r,h r/r ∂μ)) 0
  apply J.2.congr_deriv
  have E:(fun r=>D 0 r)=(fun r=>L/2*(h r/r)):=by
    funext r
    unfold D
    simp
    ring
  rw [E,integral_const_mul]

theorem actual_length_normalization {L b z:ℝ}(hL:0<L)(hb:0<b)(hz:b≤z)
    (H:RadialH)(x:X):
    HasDerivAt (lineLength L (fun r=>H.rr r x) b z) (L/z*vR H b z x) 0:=by
  apply (true_length_variation hL hb hz (H.rr_cont x)).congr_deriv
  unfold vR scaleInt
  field_simp [(hb.trans_le hz).ne'] <;>ring

theorem endpoint_length_compensation {L b z:ℝ}(hL:0<L)(hb:0<b)(hz:b≤z)
    (H:RadialH)(x:X):
    HasDerivAt (fun ε:ℝ=>lineLength L (fun r=>H.rr r x) b z ε+
      L*log ((z-ε*vR H b z x)/z)) 0 0:=by
  have D:=actual_length_normalization hL hb hz H x
  have A:=((hasDerivAt_id' (0:ℝ)).mul_const (vR H b z x)).const_sub z
  have E:= (A.div_const z).log (by simp [(hb.trans_le hz).ne'])
  apply (D.fun_add (E.const_mul L)).congr_deriv
  simp
  field_simp [(hb.trans_le hz).ne'] <;>ring

#print axioms true_length_variation
#print axioms actual_length_normalization
#print axioms endpoint_length_compensation
end AdS5CFT4.Gauge.GravityDressing
