import AdS5CFT4.Gauge.StripVacuumCurve
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! The actual d=4 boundary strip profile in AdS5. Dimensionless
slope p(t)=t³/√(1−t⁶), t=z/s; its true endpoint integrability is
proved by a square-root singular bound. The primitive Tail(t)
fixes both radial branches and the physical width coefficient.
No Beta/Gamma value is needed for the mutual-information ratio. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real MeasureTheory Set Filter
open scoped Interval Topology
def slope(t:ℝ):ℝ:=t^3/sqrt (1-t^6)
theorem gap_pos {t:ℝ}(h:t∈Ioo (0:ℝ) 1):0<1-t^6:=by
  apply sub_pos.mpr
  simpa using pow_lt_pow_left₀ h.2 h.1.le (by decide:6≠0)
theorem slope_pos {t:ℝ}(h:t∈Ioo (0:ℝ) 1):0<slope t:=by unfold slope;exact div_pos (pow_pos h.1 _) (sqrt_pos.mpr (gap_pos h))
theorem slope_cont {t:ℝ}(h:t∈Ioo (0:ℝ) 1):ContinuousAt slope t:=by
  unfold slope
  apply (continuousAt_id.pow 3).div ((continuousAt_const.sub (continuousAt_id.pow 6)).sqrt)
  exact (sqrt_pos.mpr (gap_pos h)).ne'
theorem slope_meas:Measurable slope:=by unfold slope;fun_prop
theorem powers_bound {t:ℝ}(h:t∈Ioo (0:ℝ) 1):t^6≤t∧t^3≤1:=by
  have A:t^5≤1:=by simpa using pow_le_pow_left₀ h.1.le h.2.le 5
  have B:t^6=t*t^5:=by ring
  exact ⟨by rw [B];exact mul_le_of_le_one_right h.1.le A,
    by simpa using pow_le_pow_left₀ h.1.le h.2.le 3⟩
theorem slope_bound {t:ℝ}(h:t∈Ioo (0:ℝ) 1):
    ‖slope t‖≤(1-t)^(-(1/2):ℝ):=by
  rw [Real.norm_of_nonneg (slope_pos h).le,Real.rpow_neg (sub_nonneg.mpr h.2.le),←Real.sqrt_eq_rpow]
  have G:1-t≤1-t^6:=sub_le_sub_left (powers_bound h).1 _
  have P:=sqrt_pos.mpr (sub_pos.mpr h.2)
  unfold slope
  calc _≤1/sqrt (1-t^6):=div_le_div_of_nonneg_right (powers_bound h).2 (sqrt_nonneg _)
       _≤(sqrt (1-t))⁻¹:=by rw [←one_div];exact one_div_le_one_div_of_le P (sqrt_le_sqrt G)
theorem slope_integrable:IntegrableOn slope (Ioo (0:ℝ) 1):=by
  have A:IntervalIntegrable (fun t:ℝ=>t^(-(1/2):ℝ)) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have B:IntervalIntegrable (fun t:ℝ=>(1-t)^(-(1/2):ℝ)) volume 0 1:=by
    simpa using (A.comp_sub_left 1).symm
  have C:IntegrableOn (fun t:ℝ=>(1-t)^(-(1/2):ℝ)) (Ioo 0 1):=
    B.1.mono_set Ioo_subset_Ioc_self
  apply C.mono' slope_meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  exact slope_bound ht
theorem slope_interval:IntervalIntegrable slope volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),integrableOn_Ioc_iff_integrableOn_Ioo]
  exact slope_integrable
def widthConst:ℝ:=∫t in (0:ℝ)..1,slope t
theorem width_positive:0<widthConst:=by
  unfold widthConst
  rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
  apply (integral_pos_iff_support_of_nonneg_ae _ slope_integrable).mpr
  · have S:Ioo (0:ℝ) 1⊆Function.support slope:=fun t ht=>(slope_pos ht).ne'
    have M:0<volume.restrict (Ioo (0:ℝ) 1) (Ioo 0 1):=by rw [Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo];norm_num
    exact M.trans_le (measure_mono S)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    exact (slope_pos ht).le
def tail(t:ℝ):ℝ:=∫q in t..1,slope q
theorem tail_jet {t:ℝ}(h:t∈Ioo (0:ℝ) 1):HasDerivAt tail (-slope t) t:=by
  unfold tail
  have I:IntervalIntegrable slope volume t 1:=slope_interval.mono_set (by
    rw [uIcc_of_le h.2.le,uIcc_of_le (by norm_num: (0:ℝ)≤1)]
    exact Icc_subset_Icc_left h.1.le)
  exact intervalIntegral.integral_hasDerivAt_left I (slope_meas.aestronglyMeasurable.stronglyMeasurableAtFilter) (slope_cont h)
theorem tail_cont:ContinuousOn tail (Icc (0:ℝ) 1):=by
  have J:IntegrableOn slope (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le (by norm_num: (0:ℝ)≤1),integrableOn_Icc_iff_integrableOn_Ioo]
    exact slope_integrable
  unfold tail
  simpa only [uIcc_of_le (by norm_num: (0:ℝ)≤1)] using intervalIntegral.continuousOn_primitive_interval_left J
theorem tail_at_zero:tail 0=widthConst:=rfl
theorem tail_at_one:tail 1=0:=by unfold tail;exact intervalIntegral.integral_same
theorem slope_mono {t u:ℝ}(ht:t∈Ioo (0:ℝ) 1)(hu:u∈Ioo (0:ℝ) 1)(tu:t≤u):
    slope t≤slope u:=by
  unfold slope
  have A:t^3≤u^3:=pow_le_pow_left₀ ht.1.le tu 3
  have B:t^6≤u^6:=pow_le_pow_left₀ ht.1.le tu 6
  calc _≤u^3/sqrt (1-t^6):=div_le_div_of_nonneg_right A (sqrt_nonneg _)
       _≤_:=div_le_div_of_nonneg_left (pow_nonneg hu.1.le _) (sqrt_pos.mpr (gap_pos hu)) (sqrt_le_sqrt (sub_le_sub_left B _))
theorem tail_calibration {t:ℝ}(ht:t∈Ioo (0:ℝ) 1): (1-t)*slope t≤tail t:=by
  have I:IntervalIntegrable slope volume t 1:=slope_interval.mono_set (by
    rw [uIcc_of_le ht.2.le,uIcc_of_le (by norm_num: (0:ℝ)≤1)]
    exact Icc_subset_Icc_left ht.1.le)
  have E:=intervalIntegral.integral_mono_on_of_le_Ioo ht.2.le
      (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ=>slope t) volume t 1) I
      (fun u hu=>slope_mono ht ⟨ht.1.trans hu.1,hu.2⟩ hu.1.le)
  rw [intervalIntegral.integral_const,smul_eq_mul] at E
  exact E
theorem slope_square_root {t:ℝ}(h:t∈Ioo (0:ℝ) 1):sqrt (1+slope t^2)=1/sqrt (1-t^6):=by
  unfold slope
  apply (sqrt_eq_iff_eq_sq (by positivity [gap_pos h]) (by positivity [gap_pos h])).mpr
  have G:=gap_pos h
  rw [div_pow,div_pow,sq_sqrt G.le]
  field_simp [G.ne'] <;>ring
theorem turning_momentum {L s t:ℝ}(lp:0<L)(sp:0<s)(ht:t∈Ioo (0:ℝ) 1):
    deriv (graphDensity L (s*t)) (slope t)=L^3/s^3:=by
  rw [(graph_momentum (L:=L) (z:=s*t) (slope t)).deriv,slope_square_root ht]
  unfold slope
  field_simp [sp.ne',ht.1.ne',(sqrt_pos.mpr (gap_pos ht)).ne'] <;>ring
#print axioms width_positive
#print axioms tail_jet
#print axioms tail_calibration
#print axioms turning_momentum
end AdS5CFT4.Gauge.StripVacuum
