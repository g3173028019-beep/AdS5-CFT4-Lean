import AdS5CFT4.Gauge.SolitonStripKernel
import Mathlib.Topology.Order.Compact
/-! Bind the compact integral to the actual cyclic stationary area
surface and obtain a genuine finite interior maximum for the full
connected strip family parametrized by its smooth turn. -/
noncomputable section
namespace AdS5CFT4.Gauge.SolitonStrip
open Real Set MeasureTheory Filter
open scoped Interval Topology
def bval(a:ℝ):ℝ:=1/a^4
def radius(a t:ℝ):ℝ:=a/(1-t)
def radiusD(a t:ℝ):ℝ:=a/(1-t)^2
theorem bval_mem {a:ℝ}(ha:1<a):bval a∈Ioo (0:ℝ) 1:=by
  have H:1<a^4:=by simpa using pow_lt_pow_left₀ ha (by norm_num:0≤(1:ℝ)) (by decide:4≠0)
  exact ⟨by unfold bval;positivity,by unfold bval;exact (div_lt_one (by positivity)).2 H⟩
theorem sqrt_bval {a:ℝ}(ha:1<a):sqrt (sqrt (bval a))=1/a:=by
  unfold bval
  rw [Real.sqrt_div (by norm_num),sqrt_one,show a^4=(a^2)^2 by ring,
    sqrt_sq (sq_nonneg _),Real.sqrt_div (by norm_num),sqrt_one,sqrt_sq (by linarith : 0≤a)]
theorem outside {a t:ℝ}(ha:1<a)(ht:t∈Ioo (0:ℝ) 1):a<radius a t:=by
  unfold radius
  apply (lt_div_iff₀ (sub_pos.mpr ht.2)).2
  nlinarith [mul_pos (show 0<a by linarith) ht.1]
theorem radius_jet {a t:ℝ}(ht:t∈Ioo (0:ℝ) 1):HasDerivAt (radius a) (radiusD a t) t:=by
  have D:=(hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have X:= (hasDerivAt_const t a).div D (sub_ne_zero.mpr ht.2.ne')
  convert X using 1
  · rfl
  · simp [radiusD]
theorem actual_gap_scale {a t:ℝ}(ha:1<a)(ht:t∈Ioo (0:ℝ) 1):
    H (radius a t)=radius a t^6*A (bval a) t ∧
    H (radius a t)-H a=radius a t^6*B (bval a) t ∧ H a=a^6*(1-bval a):=by
  have an:a≠0:=by linarith
  have tn:1-t≠0:=sub_ne_zero.mpr ht.2.ne'
  unfold H radius A B bval
  refine ⟨?_,?_,?_⟩ <;>field_simp [an,tn] <;>ring
theorem actual_width_kernel {a t:ℝ}(ha:1<a)(ht:t∈Ioo (0:ℝ) 1):
    shape a (radius a t)*radiusD a t=kernel (bval a) t/a:=by
  have b:=bval_mem ha
  have R:0<radius a t:=by linarith [outside ha ht,ha]
  have A0:=actual_gap_scale ha ht
  obtain ⟨x,y,_,_⟩:=gaps ⟨b.1.le,b.2.le⟩ ⟨ht.1,ht.2.le⟩
  have S:sqrt (H (radius a t))=radius a t^3*sqrt (A (bval a) t):=by
    rw [A0.1,sqrt_mul (by positivity),show radius a t^6=(radius a t^3)^2 by ring,
      sqrt_sq (pow_nonneg R.le _)]
  have U:sqrt (H (radius a t)-H a)=radius a t^3*sqrt (B (bval a) t):=by
    rw [A0.2.1,sqrt_mul (by positivity),show radius a t^6=(radius a t^3)^2 by ring,
      sqrt_sq (pow_nonneg R.le _)]
  have V:P a=a^3*sqrt (1-bval a):=by
    unfold P;rw [A0.2.2,sqrt_mul (by positivity),show a^6=(a^3)^2 by ring,sqrt_sq (by positivity)]
  unfold shape radiusD kernel
  rw [S,U,V]
  unfold radius
  field_simp [show a≠0 by linarith,sub_ne_zero.mpr ht.2.ne',(sqrt_pos.mpr x).ne',(sqrt_pos.mpr y).ne'] <;>ring

def halfCurve(a t:ℝ):ℝ:= (∫x in (0:ℝ)..t,kernel (bval a) x)/a
theorem actual_integrated_curve {a t:ℝ}(ha:1<a)(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (halfCurve a) (shape a (radius a t)*radiusD a t) t:=by
  have b:=bval_mem ha
  have J:IntervalIntegrable (kernel (bval a)) volume 0 t:=
    (kernel_integrable ⟨b.1.le,b.2.le⟩).mono_set (by
      rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right ht.2.le)
  have C:ContinuousAt (kernel (bval a)) t:=by
    obtain ⟨x,y,_,_⟩:=gaps ⟨b.1.le,b.2.le⟩ ⟨ht.1,ht.2.le⟩
    unfold kernel A B
    unfold A at x;unfold B at y
    fun_prop (disch:=positivity)
  have D:=(intervalIntegral.integral_hasDerivAt_right J
    (kernel_meas (bval a)).aestronglyMeasurable.stronglyMeasurableAtFilter C).div_const a
  rw [actual_width_kernel ha ht]
  exact D
theorem actual_boundary_width {a:ℝ}(ha:1<a):width (bval a)=2*halfCurve a 1:=by
  unfold width halfCurve;rw [sqrt_bval ha];ring
theorem width_positive {b:ℝ}(hb:b∈Ioo (0:ℝ) 1):0<width b:=by
  unfold width
  have I:IntegrableOn (kernel b) (Ioo (0:ℝ) 1):=(kernel_integrable ⟨hb.1.le,hb.2.le⟩).1.mono_set Ioo_subset_Ioc_self
  have P(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):0<kernel b t:=by
    obtain ⟨x,y,_,_⟩:=gaps ⟨hb.1.le,hb.2.le⟩ ⟨ht.1,ht.2.le⟩
    have D:=sub_pos.mpr hb.2
    have U:=sub_pos.mpr ht.2
    unfold kernel;positivity
  have J:0<∫t in (0:ℝ)..1,kernel b t:=by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    apply (integral_pos_iff_support_of_nonneg_ae _ I).mpr
    · have S:Ioo (0:ℝ) 1⊆Function.support (kernel b):=fun t ht=>(P t ht).ne'
      have M:0<volume.restrict (Ioo (0:ℝ) 1) (Ioo 0 1):=by rw [Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo];norm_num
      exact M.trans_le (measure_mono S)
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
      exact (P t ht).le
  have bp:=hb.1
  positivity
theorem genuine_finite_maximum:
    ∃b∈Ioo (0:ℝ) 1,0<width b ∧ ∀c∈Icc (0:ℝ) 1,width c≤width b:=by
  obtain ⟨b,hb,M⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) width_continuous
  have P:0<width (1/2):=width_positive (by constructor <;>norm_num)
  have Q:0<width b:=P.trans_le (M (show (1/2:ℝ)∈Icc (0:ℝ) 1 by constructor <;>norm_num))
  have lo:0<b:=by
    by_contra H
    have e:b=0:=le_antisymm (le_of_not_gt H) hb.1
    rw [e,width_endpoints.1] at Q;exact lt_irrefl _ Q
  have hi:b<1:=by
    by_contra H
    have e:b=1:=le_antisymm hb.2 (le_of_not_gt H)
    rw [e,width_endpoints.2] at Q;exact lt_irrefl _ Q
  exact ⟨b,⟨lo,hi⟩,Q,M⟩
#print axioms actual_width_kernel
#print axioms actual_integrated_curve
#print axioms genuine_finite_maximum
end AdS5CFT4.Gauge.SolitonStrip
