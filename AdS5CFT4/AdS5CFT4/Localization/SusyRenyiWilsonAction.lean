import AdS5CFT4.Localization.SusyRenyiWilsonUplift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! The actual smooth-bolt period is 2πLq. Integrate the
induced 10d string area at finite UV R and subtract its
boundary perimeter divergence. Also bound the whole positive
difference to the would-be 5d Einstein-frame NG answer:
the two finite subtracted actions are genuinely unequal for
q>1, not simply different coordinate densities. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.SusyRenyiWilson
open SusyRenyiHyperbolic SusyRenyiBolt
def action10(L q alpha R:ℝ):ℝ:=
  (2*π*L*q)/(2*π*alpha)*(∫ r in rh L w q..R,density10 L q r)-L*q*R/alpha
def action5(L q alpha R:ℝ):ℝ:=
  (2*π*L*q)/(2*π*alpha)*(∫ r in rh L w q..R,density5 L q r)-L*q*R/alpha
def excess(L q:ℝ)(r:ℝ):ℝ:=1-1/A L q r
theorem true_area{L q R:ℝ}(L0:0<L)(Q:0<q)(R0:rh L w q≤R):
    ∫r in rh L w q..R,density10 L q r=R-rh L w q:=by
  calc
    _ = ∫r in rh L w q..R,(1:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le R0
      intro r rR
      exact actual_10 L0 Q rR.1
    _ = _ := by simp
theorem renormalized{L q alpha R:ℝ}(L0:0<L)(Q:0<q)(A0:0<alpha)(R0:rh L w q≤R):
    action10 L q alpha R=-(q+1)*L^2/(2*alpha):=by
  rw [action10,true_area L0 Q R0,horizon L Q]
  unfold v
  field_simp [pi_ne_zero,A0.ne',Q.ne']
  <;>ring
theorem log_wilson{L q alpha:ℝ}(L0:0<L)(Q:0<q)(A0:0<alpha):
    Tendsto (fun R↦-action10 L q alpha R) atTop (𝓝 ((q+1)*L^2/(2*alpha))) :=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (rh L w q)] with R R0
  rw [renormalized L0 Q A0 R0]
  ring
theorem charge_pos{L q:ℝ}(L0:0<L)(Q:1<q):0<chargeParam L q:=by
  have q0:0<q:=zero_lt_one.trans Q
  have V:v q<1:=by unfold v;apply (div_lt_iff₀ (by positivity)).mpr;linarith
  exact mul_pos (mul_pos (sq_pos_of_pos L0) (v_pos q0)) (sub_pos.mpr V)
theorem excess_pos_bound{L q r:ℝ}(L0:0<L)(Q:1<q)(R:rh L w q<r):
    0<excess L q r ∧ excess L q r≤chargeParam L q/(3*r^2):=by
  have q0:0<q:=zero_lt_one.trans Q
  have r0:0<r:=(rh_pos L0 q0 w).trans R
  have P:=charge_pos L0 Q
  have Z:=A_pos L q r
  have E:=A_cube L0 q0 R.le
  have D:1<H L q r:=by
    unfold H
    have Y:0<chargeParam L q/r^2:=by positivity
    linarith
  have Z1:1<A L q r:=by
    by_contra! B
    exact (not_lt_of_ge (show (A L q r)^3≤1 by simpa using pow_le_pow_left₀ Z.le B 3)) (E ▸ D)
  have denom:0<A L q r*((A L q r)^2+A L q r+1):=by positivity
  have F:excess L q r=chargeParam L q/r^2/(A L q r*((A L q r)^2+A L q r+1)):=by
    unfold excess
    have Y:(A L q r)^3-1=chargeParam L q/r^2:=by rw [E,H];ring
    rw [←Y]
    field_simp [Z.ne',show (A L q r)^2+A L q r+1≠0 by positivity]
    <;>ring
  rw [F]
  constructor
  · positivity
  · have D3:3≤A L q r*((A L q r)^2+A L q r+1):=by
      have E2:1≤(A L q r)^2:=by simpa using pow_le_pow_left₀ zero_le_one Z1.le 2
      nlinarith [mul_nonneg (sub_nonneg.mpr Z1.le) (show 0≤(A L q r)^2+A L q r+1 by positivity)]
    calc _≤(chargeParam L q/r^2)/3:=div_le_div_of_nonneg_left (by positivity) (by norm_num) D3
         _=_:=by ring
theorem excess_meas(L q:ℝ):Measurable (excess L q):=by
  unfold excess A h P harm
  fun_prop
theorem excess_L1{L q:ℝ}(L0:0<L)(Q:1<q):IntegrableOn (excess L q) (Ioi (rh L w q)):=by
  have q0:0<q:=zero_lt_one.trans Q
  have B:=integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) (rh_pos L0 q0 w)
  have G:IntegrableOn (fun r:ℝ↦chargeParam L q/(3*r^2)) (Ioi (rh L w q)):=by
    have BI:IntegrableOn (fun r:ℝ↦chargeParam L q/3*r^(-2:ℝ)) (Ioi (rh L w q)):=B.const_mul _
    apply BI.congr_fun _ measurableSet_Ioi
    intro r R
    have r0:0<r:=(rh_pos L0 q0 w).trans R
    dsimp only
    rw [Real.rpow_neg r0.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
    ring
  refine G.mono' (excess_meas L q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r R
  have E:=excess_pos_bound L0 Q R
  rw [Real.norm_eq_abs,abs_of_pos E.1]
  exact E.2
theorem excess_integral_pos{L q:ℝ}(L0:0<L)(Q:1<q):
    0<∫r in Ioi (rh L w q),excess L q r:=by
  apply (integral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r R using (excess_pos_bound L0 Q R).1.le)
    (excess_L1 L0 Q)).mpr
  have B:Ioo (rh L w q) (rh L w q+1)⊆Function.support (excess L q):=
    fun r (R: r∈Ioo (rh L w q) (rh L w q+1))↦(excess_pos_bound L0 Q R.1).1.ne'
  have C0:0<volume.restrict (Ioi (rh L w q)) (Ioo (rh L w q) (rh L w q+1)):=by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (fun r (R:r∈Ioo (rh L w q) (rh L w q+1))↦R.1),Real.volume_Ioo]
    simp
  exact C0.trans_le (measure_mono B)
theorem wrong_subtracted_difference{L q alpha R:ℝ}(L0:0<L)(Q:1<q)(A0:0<alpha)(R0:rh L w q≤R):
    action10 L q alpha R-action5 L q alpha R=L*q/alpha*(∫r in rh L w q..R,excess L q r):=by
  have q0:0<q:=zero_lt_one.trans Q
  have E:IntervalIntegrable (excess L q) volume (rh L w q) R:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le R0).mpr
      ((excess_L1 L0 Q).mono_set (fun r Rr↦Rr.1))
  have E1:IntervalIntegrable (fun r↦(1:ℝ)-excess L q r) volume (rh L w q) R:=
    intervalIntegrable_const.sub E
  have F:(∫r in rh L w q..R,density5 L q r)=∫r in rh L w q..R,1-excess L q r:=by
    apply intervalIntegral.integral_congr_Ioo_of_le R0
    intro r Rr
    rw [actual_5 L0 q0 Rr.1]
    unfold excess;ring
  rw [action10,action5,true_area L0 q0 R0,F,intervalIntegral.integral_sub intervalIntegrable_const E,intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one]
  field_simp [pi_ne_zero,A0.ne']
  <;>ring
theorem true_difference_limit{L q alpha:ℝ}(L0:0<L)(Q:1<q)(A0:0<alpha):
    Tendsto (fun R↦action10 L q alpha R-action5 L q alpha R) atTop
      (𝓝 (L*q/alpha*(∫r in Ioi (rh L w q),excess L q r))) ∧
      0<L*q/alpha*(∫r in Ioi (rh L w q),excess L q r):=by
  constructor
  · have T:=(intervalIntegral_tendsto_integral_Ioi (rh L w q) (excess_L1 L0 Q) tendsto_id).const_mul (L*q/alpha)
    apply T.congr'
    filter_upwards [eventually_ge_atTop (rh L w q)] with R R0
    exact (wrong_subtracted_difference L0 Q A0 R0).symm
  · exact mul_pos (by positivity [zero_lt_one.trans Q]) (excess_integral_pos L0 Q)
#print axioms log_wilson
#print axioms true_difference_limit
end AdS5CFT4.Localization.SusyRenyiWilson
