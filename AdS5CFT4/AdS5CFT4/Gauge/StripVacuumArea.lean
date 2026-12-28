import AdS5CFT4.Gauge.StripVacuumKernel
/-! Actual one-turn pure AdS5 strip area at common physical UV
cutoff. The divergent piece is subtracted analytically before
the limit; the finite coefficient is computed from the very
same width integral, without an inferred scaling prefactor. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set Filter MeasureTheory
open scoped Interval Topology
def areaKernel(t:ℝ):ℝ:=1/(t^3*sqrt (1-t^6))
theorem kernel_nonneg {t:ℝ}(h:t∈Ioo (0:ℝ) 1):0≤areaKernel t:=by unfold areaKernel;exact div_nonneg zero_le_one (mul_nonneg (pow_nonneg h.1.le _) (sqrt_nonneg _))
theorem area_slope {t:ℝ}(h:t∈Ioo (0:ℝ) 1):areaKernel t=slope t/t^6:=by
  unfold areaKernel slope
  field_simp [h.1.ne',(sqrt_pos.mpr (gap_pos h)).ne'] <;>ring
theorem area_interval {a:ℝ}(ap:0<a)(a1:a≤1):IntervalIntegrable areaKernel volume a 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le a1,integrableOn_Ioc_iff_integrableOn_Ioo]
  have S:Ioo a 1⊆Ioo (0:ℝ) 1:=fun t ht=>⟨ap.trans ht.1,ht.2⟩
  have I:IntegrableOn (fun t=>slope t/a^6) (Ioo a 1):=(slope_integrable.mono_set S).div_const _
  have M:Measurable areaKernel:=by unfold areaKernel;fun_prop
  apply I.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  have H:=S ht
  rw [Real.norm_of_nonneg (kernel_nonneg H),area_slope H]
  exact div_le_div_of_nonneg_left (slope_pos H).le (by positivity) (pow_le_pow_left₀ ap.le ht.1.le _)
def areaPrimitive(t:ℝ):ℝ:=sqrt (1-t^6)/t^2
theorem area_primitive_jet {t:ℝ}(h:t∈Ioo (0:ℝ) 1):
    HasDerivAt areaPrimitive (-2*areaKernel t-slope t) t:=by
  unfold areaPrimitive
  have A:=((hasDerivAt_pow 6 t).const_sub 1).sqrt (gap_pos h).ne'
  apply (A.fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 h.1.ne')).congr_deriv
  unfold areaKernel slope
  have S:sqrt (1-t^6)^2=1-t^6:=sq_sqrt (gap_pos h).le
  field_simp [h.1.ne',(sqrt_pos.mpr (gap_pos h)).ne']
  ring_nf
  rw [S]
  ring
theorem exact_cut_area {a:ℝ}(ap:0<a)(a1:a≤1):
    (∫t in a..1,areaKernel t)=areaPrimitive a/2-tail a/2:=by
  have P:ContinuousOn areaPrimitive (Icc a 1):=by
    unfold areaPrimitive
    exact ((continuousOn_const.sub ((continuous_id.pow 6).continuousOn)).sqrt).div
      ((continuous_id.pow 2).continuousOn) (fun t ht=>pow_ne_zero _ (ap.trans_le ht.1).ne')
  have I:=area_interval ap a1
  have S:IntervalIntegrable slope volume a 1:=slope_interval.mono_set (by
    rw [uIcc_of_le a1,uIcc_of_le (by norm_num: (0:ℝ)≤1)]
    exact Icc_subset_Icc_left ap.le)
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a1 P
    (fun t ht=>area_primitive_jet ⟨ap.trans ht.1,ht.2⟩) ((I.const_mul (-2)).sub S)
  rw [intervalIntegral.integral_sub (I.const_mul (-2)) S,intervalIntegral.integral_const_mul] at E
  unfold tail
  have B:areaPrimitive 1=0:=by norm_num [areaPrimitive]
  rw [B] at E
  linarith
def physicalX (s z:ℝ):ℝ:=s*tail (z/s)
theorem physical_graph_jet {s z:ℝ}(sp:0<s)(zp:0<z)(zs:z<s):
    HasDerivAt (physicalX s) (-slope (z/s)) z:=by
  have H:z/s∈Ioo (0:ℝ) 1:=⟨div_pos zp sp,(div_lt_one sp).mpr zs⟩
  have B:=((tail_jet H).comp z ((hasDerivAt_id' z).div_const s)).const_mul s
  apply B.congr_deriv
  field_simp [sp.ne'] <;>ring
theorem physical_width(s:ℝ):physicalX s 0=s*widthConst ∧ physicalX s s=0:=by
  constructor
  · simp [physicalX,tail_at_zero]
  · by_cases h:s=0 <;>simp [physicalX,h,div_self,tail_at_one]
theorem physical_branch_density {L s z:ℝ}(lp:0<L)(sp:0<s)(zp:0<z)(zs:z<s):
    graphDensity L z (-slope (z/s))=L^3/s^3*areaKernel (z/s):=by
  unfold graphDensity curveDensity
  rw [neg_sq,show slope (z/s)^2+(1:ℝ)^2=1+slope (z/s)^2 by ring,
    slope_square_root ⟨div_pos zp sp,(div_lt_one sp).mpr zs⟩]
  unfold areaKernel
  field_simp [sp.ne',zp.ne'] <;>ring
def cutArea (L s ε:ℝ):ℝ:=2*L^3/s^2*(∫t in ε/s..1,areaKernel t)
theorem actual_cut_area {L s ε:ℝ}(lp:0<L)(sp:0<s)(ep:0<ε)(es:ε<s):
    2*(∫z in ε..s,graphDensity L z (-slope (z/s)))=cutArea L s ε:=by
  rw [intervalIntegral.integral_congr_Ioo_of_le es.le
    (fun z hz=>physical_branch_density lp sp (ep.trans hz.1) hz.2)]
  unfold cutArea
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_div areaKernel sp.ne',div_self sp.ne',smul_eq_mul]
  field_simp [sp.ne'] <;>ring
#print axioms area_primitive_jet
#print axioms exact_cut_area
#print axioms actual_cut_area
end AdS5CFT4.Gauge.StripVacuum
