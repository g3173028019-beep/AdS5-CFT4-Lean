import AdS5CFT4.Gauge.BlackVolumeIntegrable
/-! Actual renormalized volume difference from P times the
advanced-clock integral. The finite remainder is uniformly
bounded near the interior double root. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackVolume
open Real Set MeasureTheory Filter
open scoped Interval Topology
def excess(b x:ℝ):ℝ:=rad b x^3/(4*(sqrt (discr b x)+mom b))-1/(4*rad b x)
theorem root_upper {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):
    sqrt (discr b x)+mom b≤b+x:=by
  have P:0<mom b:=mom_pos hb
  have Q:mom b≤1/2:=by nlinarith [max_momSq b,sq_nonneg (mom b-1/2)]
  have H:discr b x≤(x+b-1/2)^2:=by unfold discr;nlinarith [sq_nonneg (b-1/2)]
  have R:0≤x+b-1/2:=by linarith [hb.1]
  have E:=sqrt_le_sqrt H
  rw [sqrt_sq R] at E
  linarith
theorem exact_excess {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):
    excess b x=(b+x-(sqrt (discr b x)+mom b))/(4*rad b x*(sqrt (discr b x)+mom b)):=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1])
  have Q:0<sqrt (discr b x)+mom b:=by positivity [mom_pos hb,discr_pos hb hx]
  unfold excess
  field_simp [A.ne',Q.ne']
  have H:=rad_pow4 (b:=b) (x:=x) (by linarith [hb.1])
  nlinarith
theorem excess_positive {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):0≤excess b x:=by
  rw [exact_excess hb hx]
  exact div_nonneg (sub_nonneg.mpr (root_upper hb hx)) (by positivity [rad_pos (b:=b) (x:=x) (by linarith [hb.1]),mom_pos hb,discr_pos hb hx])
theorem actual_density_split {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):
    volumeKernel b x=mom b*timeKernel b x+1/(4*rad b x)+excess b x:=by
  have G:0<sqrt (discr b x):=sqrt_pos.mpr (discr_pos hb hx)
  have P:=mom_pos hb
  have R:0<rad b x:=rad_pos (by linarith [hb.1])
  unfold volumeKernel timeKernel excess
  field_simp [R.ne',G.ne',show sqrt (discr b x)+mom b≠0 by positivity] <;>ring
theorem excess_small_bound {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:x∈Ioo (0:ℝ) 1):
    excess b x≤1/(2*mom b):=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1,hx.1])
  have S:=sqrt_nonneg (discr b x)
  have P:=mom_pos hb
  unfold excess
  calc
    _≤rad b x^3/(4*(sqrt (discr b x)+mom b)):=sub_le_self _ (by positivity)
    _≤2/(4*(sqrt (discr b x)+mom b)):=div_le_div_of_nonneg_right (rad_small hb hx) (by positivity)
    _≤2/(4*mom b):=div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _=_:=by ring
theorem excess_far_bound {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:1<x):
    excess b x≤x^(-5/4:ℝ)/4:=by
  have X:0<x:=by linarith
  have A:0<rad b x:=rad_pos (by linarith [hb.1])
  have P:=mom_pos hb
  have S:=discr_ge_sq hb X
  have Q:0<quarter x:=by unfold quarter;positivity
  obtain ⟨R,_⟩:=rad_large hb hx
  rw [exact_excess hb X]
  calc
    _≤1/(4*rad b x*(sqrt (discr b x)+mom b)):=div_le_div_of_nonneg_right (by linarith [hb.2]) (by positivity)
    _≤1/(4*quarter x*x):=by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      gcongr <;> linarith
    _=1/(x*quarter x)/4:=by ring
    _=_:=by rw [tail_identity X]
theorem excess_meas(b:ℝ):Measurable (excess b):=by unfold excess rad discr mom;fun_prop
theorem excess_near_integrable {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    IntegrableOn (excess b) (Ioc 0 1):=by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have I:IntegrableOn (fun _:ℝ=>(1/(2*mom b))) (Ioo (0:ℝ) 1):=
    (intervalIntegrable_const:IntervalIntegrable (fun _:ℝ=>1/(2*mom b)) volume 0 1).1.mono_set Ioo_subset_Ioc_self
  apply I.mono' (excess_meas b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (excess_positive hb hx.1)]
  exact excess_small_bound hb hx
theorem excess_far_integrable {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    IntegrableOn (excess b) (Ioi 1):=by
  have A:IntegrableOn (fun x:ℝ=>x^(-5/4:ℝ)) (Ioi 1):=integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  apply (A.div_const 4).mono' (excess_meas b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (excess_positive hb ((show (0:ℝ)<1 by norm_num).trans hx))]
  exact excess_far_bound hb hx
theorem all_excess_integrable {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    IntegrableOn (excess b) (Ioi 0):=by
  have H:Ioc (0:ℝ) 1∪Ioi 1=Ioi 0:=by
    ext x; constructor
    · rintro (h|h)
      · exact h.1
      · exact (show (0:ℝ)<1 by norm_num).trans (show 1<x from h)
    · intro h
      by_cases E:x≤1
      · exact Or.inl ⟨h,E⟩
      · exact Or.inr (not_le.mp E)
  rw [←H,integrableOn_union]
  exact ⟨excess_near_integrable hb,excess_far_integrable hb⟩
def excessTotal(b:ℝ):ℝ:=∫x in Ioi (0:ℝ),excess b x
theorem uniform_excess {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(h3:b≤3/4):
    0≤excessTotal b∧excessTotal b≤3:=by
  have P:=mom_pos hb
  have R:1/4≤mom b:=by
    have G:mom b^2=b*(1-b):=sq_sqrt (mul_nonneg (by linarith [hb.1]) (sub_nonneg.mpr hb.2.le))
    have H:1/16≤b*(1-b):=by
      have E:(1/4:ℝ)≤1-b:=by linarith
      have F:=mul_le_mul_of_nonneg_left E (show 0≤b by linarith [hb.1])
      linarith [hb.1]
    nlinarith
  have M:1/(2*mom b)≤2:=by apply (div_le_iff₀ (by positivity)).2;linarith
  constructor
  · unfold excessTotal
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact excess_positive hb hx
  · have H:Ioc (0:ℝ) 1∪Ioi 1=Ioi 0:=by
      ext x; constructor
      · rintro (h|h)
        · exact h.1
        · exact (show (0:ℝ)<1 by norm_num).trans (show 1<x from h)
      · intro h
        by_cases E:x≤1
        · exact Or.inl ⟨h,E⟩
        · exact Or.inr (not_le.mp E)
    have Near:(∫x in Ioc (0:ℝ) 1,excess b x)≤2:=by
      have I:IntervalIntegrable (excess b) volume 0 1:=intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.2 (excess_near_integrable hb)
      have L:=intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one I
        (intervalIntegrable_const:IntervalIntegrable (fun _:ℝ=>(2:ℝ)) volume 0 1)
        (fun x hx=>(excess_small_bound hb hx).trans M)
      rw [intervalIntegral.integral_of_le zero_le_one] at L
      norm_num at L
      exact L
    have Far:(∫x in Ioi (1:ℝ),excess b x)≤1:=by
      have T:IntegrableOn (fun x:ℝ=>x^(-5/4:ℝ)/4) (Ioi 1):=
        (integrableOn_Ioi_rpow_of_lt (by norm_num:(-5/4:ℝ)< -1) zero_lt_one).div_const _
      have L:=setIntegral_mono_on (excess_far_integrable hb) T measurableSet_Ioi (fun x hx=>excess_far_bound hb hx)
      rw [integral_div,integral_Ioi_rpow_of_lt (by norm_num:(-5/4:ℝ)< -1) zero_lt_one] at L
      norm_num at L
      exact L
    unfold excessTotal
    rw [←H,setIntegral_union (by simp [Set.disjoint_left]) measurableSet_Ioi
      (excess_near_integrable hb) (excess_far_integrable hb)]
    linarith
#print axioms actual_density_split
#print axioms uniform_excess
end AdS5CFT4.Gauge.BlackVolume
