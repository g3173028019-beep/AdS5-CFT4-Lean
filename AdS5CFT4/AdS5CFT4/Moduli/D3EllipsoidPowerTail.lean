import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Topology.Order.LeftRightNhds
/-! Analytic control of a positive weighted real power near a
radial endpoint. The integrated asymptotic follows from the actual
integral bounds, while the nonintegrable case is a genuine failure
of finite conformal distance. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real MeasureTheory Set Filter
open scoped Topology
theorem weighted_power_bounds {f w:ℝ→ℝ}{p C lo hi:ℝ}
    (hp: -1<p)(hl:lo<C)(hu:C<hi)(hup:0<hi)
    (fm:Measurable f)(fp:∀x,0<x→0≤f x)
    (eq:∀x,0<x→f x=w x*x^p)(lim:Tendsto w (𝓝[>]0) (𝓝 C)):
    ∀ᶠ r in 𝓝[>] (0:ℝ),IntervalIntegrable f volume 0 r∧
      lo/(p+1)≤(∫x in (0:ℝ)..r,f x)/r^(p+1)∧
      (∫x in (0:ℝ)..r,f x)/r^(p+1)≤hi/(p+1):=by
  have ev:∀ᶠ x in 𝓝[>] (0:ℝ),lo<w x∧w x<hi:=
    lim.eventually ((eventually_gt_nhds hl).and (eventually_lt_nhds hu))
  obtain ⟨d,dp,hd⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  filter_upwards [Ioo_mem_nhdsGT dp] with r hr
  have rp:0<r:=hr.1
  have K:0<p+1:=by linarith
  have hpow:IntervalIntegrable (fun x:ℝ=>x^p) volume 0 r:=intervalIntegral.intervalIntegrable_rpow' hp
  have Hpow:IntegrableOn (fun x:ℝ=>x^p) (Ioc 0 r):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le rp.le).mp hpow
  have eu:∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) r), f x≤hi*x^p:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    rw [eq x hx.1]
    exact mul_le_mul_of_nonneg_right (hd ⟨hx.1,hx.2.trans hr.2.le⟩).2.le (rpow_nonneg hx.1.le _)
  have el:∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) r),lo*x^p≤f x:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    rw [eq x hx.1]
    exact mul_le_mul_of_nonneg_right (hd ⟨hx.1,hx.2.trans hr.2.le⟩).1.le (rpow_nonneg hx.1.le _)
  have hf:IntegrableOn f (Ioc 0 r):=by
    apply (Hpow.const_mul hi).mono' fm.aestronglyMeasurable
    filter_upwards [eu,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx hx'
    rwa [Real.norm_eq_abs,abs_of_nonneg (fp x hx'.1)]
  have fI:IntervalIntegrable f volume 0 r:=(intervalIntegrable_iff_integrableOn_Ioc_of_le rp.le).mpr hf
  have rI:(∫x in (0:ℝ)..r,x^p)=r^(p+1)/(p+1):=by
    rw [integral_rpow (Or.inl hp),zero_rpow K.ne',sub_zero]
  have Iup:(∫x in (0:ℝ)..r,f x)≤hi*(r^(p+1)/(p+1)):=by
    rw [←rI,←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le rp.le,intervalIntegral.integral_of_le rp.le]
    exact integral_mono_ae hf (Hpow.const_mul hi) eu
  have Idown:lo*(r^(p+1)/(p+1))≤(∫x in (0:ℝ)..r,f x):=by
    rw [←rI,←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le rp.le,intervalIntegral.integral_of_le rp.le]
    exact integral_mono_ae (Hpow.const_mul lo) hf el
  refine ⟨fI,(le_div_iff₀ (rpow_pos_of_pos rp _)).mpr ?_,(div_le_iff₀ (rpow_pos_of_pos rp _)).mpr ?_⟩
  · exact (show lo/(p+1)*r^(p+1)=lo*(r^(p+1)/(p+1)) by ring).le.trans Idown
  · exact Iup.trans (show hi*(r^(p+1)/(p+1))=hi/(p+1)*r^(p+1) by ring).le
theorem weighted_power_tail_limit {f w:ℝ→ℝ}{p C:ℝ}
    (hp: -1<p)(Cp:0<C)(fm:Measurable f)(fp:∀x,0<x→0≤f x)
    (eq:∀x,0<x→f x=w x*x^p)(lim:Tendsto w (𝓝[>]0) (𝓝 C)):
    Tendsto (fun r=>(∫x in (0:ℝ)..r,f x)/r^(p+1)) (𝓝[>]0) (𝓝 (C/(p+1))) :=by
  have K:0<p+1:=by linarith
  apply tendsto_order.2
  constructor
  · intro b hb
    let lo:ℝ:=(b*(p+1)+C)/2
    have e:b*(p+1)<C:=(lt_div_iff₀ K).mp hb
    have lc:lo<C:=by dsimp [lo];linarith
    have bl:b<lo/(p+1):=by apply (lt_div_iff₀ K).mpr;dsimp [lo];linarith
    exact (weighted_power_bounds hp lc (show C<C+1 by linarith) (by positivity) fm fp eq lim).mono
      (fun r hr=>bl.trans_le hr.2.1)
  · intro b hb
    let hi:ℝ:=(b*(p+1)+C)/2
    have e:C<b*(p+1):=(div_lt_iff₀ K).mp hb
    have hc:C<hi:=by dsimp [hi];linarith
    have hh:hi/(p+1)<b:=by apply (div_lt_iff₀ K).mpr;dsimp [hi];linarith
    exact (weighted_power_bounds hp (show C-1<C by linarith) hc (Cp.trans hc) fm fp eq lim).mono
      (fun r hr=>hr.2.2.trans_lt hh)
theorem weighted_power_divergence {f w:ℝ→ℝ}{p C:ℝ}(hp:p≤ -1)(Cp:0<C)
    (eq:∀x,0<x→f x=w x*x^p)(lim:Tendsto w (𝓝[>]0) (𝓝 C))
    {r:ℝ}(rp:0<r):¬IntegrableOn f (Ioc 0 r):=by
  intro I
  have ev:∀ᶠ x in 𝓝[>] (0:ℝ),C/2<w x:=lim.eventually (eventually_gt_nhds (by linarith))
  obtain ⟨d,dp,hd⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp ev
  let b:=min r d
  have bp:0<b:=lt_min rp dp
  have Ib:IntegrableOn f (Ioo 0 b):=I.mono_set (fun x hx=>⟨hx.1,hx.2.le.trans (min_le_left _ _)⟩)
  have H:IntegrableOn (fun x:ℝ=>x^p) (Ioo 0 b):=by
    have M:Measurable (fun x:ℝ=>x^p):=by fun_prop
    apply (Ib.div_const (C/2)).mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hx.1.le _),eq x hx.1]
    apply (le_div_iff₀ (by positivity :0<C/2)).mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hd ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩).le (rpow_nonneg hx.1.le _)
  exact (not_lt.mpr hp) ((intervalIntegral.integrableOn_Ioo_rpow_iff bp).mp H)
#print axioms weighted_power_tail_limit
#print axioms weighted_power_divergence
end AdS5CFT4.Moduli.Ellipsoid
