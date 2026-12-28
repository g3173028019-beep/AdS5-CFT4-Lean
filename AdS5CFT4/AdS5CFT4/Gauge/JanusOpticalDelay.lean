import AdS5CFT4.Gauge.JanusCentralOptical
/-! Selected central optical delay. Unlike a generic causal-wedge
proof, this is the actual central radial null curve at the two
global AdS4 center endpoints. The integral is finite for every
regular subcritical branch; it exceeds the pure AdS value π for
nontrivial charge and diverges toward the actual double root.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTau
open AdS5CFT4.Protected.DilatonJanus Real Set Filter MeasureTheory
open scoped Topology Interval
theorem optical_integrable {t:ℝ}(ht:1≤t)(hu:t<4/3):
    IntervalIntegrable (opticalKernel t) volume 0 1:=by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  rw [←integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  have B:= (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp baseline_integrable
  rw [←integrableOn_congr_set_ae Ioo_ae_eq_Ioc] at B
  apply (B.const_mul ((sqrt (lowerQ t))⁻¹)).mono'
    (show Measurable (opticalKernel t) by unfold opticalKernel normQ w;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with v hv
  have p:0<1-v^2:=by nlinarith [mul_lt_mul_of_pos_left hv.2 hv.1,hv.2]
  have q:0<normQ t v:=normQ_positive ht hu ⟨hv.1.le,hv.2.le⟩
  have l:0<lowerQ t:=positive_lowerQ ht hu
  have E:sqrt (lowerQ t)≤sqrt (normQ t v):=sqrt_le_sqrt (normQ_lower ht hu ⟨hv.1.le,hv.2.le⟩)
  rw [Real.norm_eq_abs,abs_of_pos (by unfold opticalKernel;exact one_div_pos.mpr (mul_pos (sqrt_pos.2 p) (sqrt_pos.2 q)))]
  unfold opticalKernel baselineOptical
  calc
    _=(sqrt (normQ t v))⁻¹*(sqrt (1-v^2))⁻¹:=by ring
    _≤_:=by
      simp only [one_div]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (sqrt_pos.2 q) (sqrt_pos.2 l)).mpr E)
        (inv_nonneg.mpr (sqrt_nonneg _))
theorem optical_normalized_mono {s t v:ℝ}(hs:1≤s)(h:s≤t)(hu:t<4/3)(hv:v∈Ioo (0:ℝ) 1):
    opticalKernel s v≤opticalKernel t v:=by
  have p:0<1-v^2:=by nlinarith [mul_lt_mul_of_pos_left hv.2 hv.1,hv.2]
  have q:0<normQ t v:=normQ_positive (hs.trans h) hu ⟨hv.1.le,hv.2.le⟩
  unfold opticalKernel
  apply one_div_le_one_div_of_le (mul_pos (sqrt_pos.2 p) (sqrt_pos.2 q))
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (normQ_mono hs h ⟨hv.1.le,hv.2.le⟩)) (sqrt_nonneg _)
theorem opticalWidth_mono {s t:ℝ}(hs:1≤s)(h:s≤t)(hu:t<4/3):
    opticalWidth s≤opticalWidth t:=by
  unfold opticalWidth
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  have I:= (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (optical_integrable hs (h.trans_lt hu))
  have J:= (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (optical_integrable (hs.trans h) hu)
  rw [←integrableOn_congr_set_ae Ioo_ae_eq_Ioc] at I J
  apply setIntegral_mono_on I J measurableSet_Ioo
  intro v hv
  exact optical_normalized_mono hs h hu hv

theorem optical_lower_bound {t:ℝ}(ht:1≤t)(hu:t<4/3):
    sqrt t*π≤opticalWidth t:=by
  have p:0<t:=by linarith
  have E:∀v∈Ioo (0:ℝ) 1,sqrt t*baselineOptical v≤opticalKernel t v:=by
    intro v hv
    have w0:0≤w v:=(w_bounds ⟨hv.1.le,hv.2.le⟩).1
    have v0:0<1-v^2:=by nlinarith [mul_lt_mul_of_pos_left hv.2 hv.1,hv.2]
    have Q0:0<normQ t v:=normQ_positive ht hu ⟨hv.1.le,hv.2.le⟩
    have J:normQ t v≤1/t:=by
      have a:0≤lam t:=(lam_bounds ht hu).1
      have H:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤1+w v+w v^2+w v^3 by nlinarith [sq_nonneg (w v),pow_nonneg w0 3]) a
      have e:1-lam t=1/t:=by unfold lam;field_simp [p.ne'];ring
      unfold normQ;linarith
    have V:sqrt (normQ t v)≤(sqrt t)⁻¹:=by
      rw [←sqrt_inv]
      simpa only [one_div] using sqrt_le_sqrt J
    unfold baselineOptical opticalKernel
    have K:sqrt t≤(sqrt (normQ t v))⁻¹:=by
      have H:= (inv_le_inv₀ (inv_pos.2 (sqrt_pos.2 p)) (sqrt_pos.2 Q0)).mpr V
      rwa [inv_inv] at H
    calc
      _=sqrt t*(sqrt (1-v^2))⁻¹:=by ring
      _≤(sqrt (normQ t v))⁻¹*(sqrt (1-v^2))⁻¹:=
        mul_le_mul_of_nonneg_right K (sqrt_nonneg _ |> inv_nonneg.mpr)
      _= _:=by ring
  have I:IntervalIntegrable (fun v=>sqrt t*baselineOptical v) volume 0 1:=baseline_integrable.const_mul _
  have J:=optical_integrable ht hu
  have K:(∫v in (0:ℝ)..1,sqrt t*baselineOptical v)≤∫v in (0:ℝ)..1,opticalKernel t v:=by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    have i:=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp I
    have j:=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp J
    rw [←integrableOn_congr_set_ae Ioo_ae_eq_Ioc] at i j
    exact setIntegral_mono_on i j measurableSet_Ioo E
  rw [intervalIntegral.integral_const_mul,baseline_exact] at K
  unfold opticalWidth
  linarith
theorem strict_optical_delay {t:ℝ}(ht:1<t)(hu:t<4/3):
    π<opticalWidth t:=by
  apply lt_of_lt_of_le _ (optical_lower_bound ht.le hu)
  have h:1<sqrt t:=by simpa using sqrt_lt_sqrt (by norm_num:0≤(1:ℝ)) ht
  nlinarith only [mul_lt_mul_of_pos_right h pi_pos]

theorem optical_ge_jump {t:ℝ}(ht:1≤t)(hu:t<4/3):
    normalizedJump t≤sqrt 6*opticalWidth t:=by
  have E:∀v∈Ioo (0:ℝ) 1,normKernel t v≤opticalKernel t v:=by
    intro v hv
    have V:0<w v:=by unfold w;nlinarith [mul_lt_mul_of_pos_left hv.2 hv.1,hv.2]
    have le:w v≤1:=(w_bounds ⟨hv.1.le,hv.2.le⟩).2
    have Q0:0<normQ t v:=normQ_positive ht hu ⟨hv.1.le,hv.2.le⟩
    have W:w v≤(sqrt (1-v^2))⁻¹:=by
      calc
        _≤1:=le
        _≤_:=by
          apply (one_le_inv₀ (sqrt_pos.2 V)).2
          simpa [w] using sqrt_le_sqrt le
    unfold normKernel opticalKernel
    calc
      _≤(sqrt (1-v^2))⁻¹/sqrt (normQ t v):=div_le_div_of_nonneg_right W (sqrt_nonneg _)
      _= _:=by ring
  have K:(∫v in (0:ℝ)..1,normKernel t v)≤∫v in (0:ℝ)..1,opticalKernel t v:=by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    have I:IntervalIntegrable (normKernel t) volume 0 1:=
      ((normKernel_cont ht hu).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    have J:=optical_integrable ht hu
    have i:=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp I
    have j:=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp J
    rw [←integrableOn_congr_set_ae Ioo_ae_eq_Ioc] at i j
    exact setIntegral_mono_on i j measurableSet_Ioo E
  have B:0≤∫v in (0:ℝ)..1,normKernel t v:=intervalIntegral.integral_nonneg zero_le_one
    (fun v hv=>normKernel_nonneg hv)
  have L:sqrt (24*lam t)≤sqrt 6:=sqrt_le_sqrt (by linarith [(lam_bounds ht hu).2])
  unfold normalizedJump opticalWidth
  have J:=mul_le_mul_of_nonneg_right L B
  have H:=mul_le_mul_of_nonneg_left K (sqrt_nonneg 6)
  linarith

theorem opticalWidth_critical:
    Tendsto opticalWidth (𝓝[<] (4/3:ℝ)) atTop:=by
  apply tendsto_atTop.2
  intro M
  obtain ⟨t,ht,hu,hM⟩:=jump_unbounded (sqrt 6*|M|)
  have P:sqrt 6*|M|<sqrt 6*opticalWidth t:=hM.trans_le (optical_ge_jump ht hu)
  have L:|M|<opticalWidth t:=by
    by_contra! H
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left H (sqrt_nonneg 6))) P
  filter_upwards [self_mem_nhdsWithin (s:=Iio (4/3:ℝ)),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with r hr htr
  exact (le_abs_self M).trans (L.le.trans (opticalWidth_mono ht htr.le hr))
#print axioms strict_optical_delay
#print axioms opticalWidth_critical
end AdS5CFT4.Gauge.JanusTau
