import AdS5CFT4.Gauge.BFThermalMixedScale
/-! The actual logarithmic regular solution has a controlled canonical
radial flux at the BF boundary. The error times log z tends to zero,
needed for the finite quadratic-form boundary term. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Moduli.BFScreen
def horizonFlux:ℝ→ℝ:=flux horizonY horizonD
def fluxSource(z:ℝ):ℝ:=4*z^3*horizonY z
def limitFlux:ℝ:= -(∫z in (0:ℝ)..1,fluxSource z)
theorem flux_source_small:Tendsto fluxSource (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have Z:Tendsto (fun z:ℝ=>z^3) (𝓝[>] 0) (𝓝 0):=by
    have C:ContinuousAt (fun z:ℝ=>z^3) 0:=by fun_prop
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have L:Tendsto (fun z:ℝ=>z^3*log z) (𝓝[>] 0) (𝓝 0):=by
    have H:=tendsto_log_mul_rpow_nhdsGT_zero (by norm_num:0<(3:ℝ))
    simpa [rpow_natCast,mul_comm] using H
  have T:=((Z.mul physical_series_finite).sub (L.const_mul (4/π))).const_mul 4
  simp only [zero_mul,mul_zero,sub_zero] at T
  apply T.congr'
  filter_upwards with z
  unfold fluxSource
  ring
theorem flux_source_cont:ContinuousOn fluxSource (Icc (0:ℝ) 1):=by
  intro z hz
  by_cases h:z=0
  · subst z
    have H:Tendsto fluxSource (𝓝[≥] (0:ℝ)) (𝓝 (fluxSource 0)):=by
      rw [show fluxSource 0=0 by simp [fluxSource]]
      rw [←Ioi_union_left,nhdsWithin_union,Filter.tendsto_sup]
      refine ⟨flux_source_small,?_⟩
      rw [nhdsWithin_singleton]
      simpa [fluxSource] using tendsto_pure_nhds fluxSource (0:ℝ)
    exact H.mono_left (nhdsWithin_mono _ Icc_subset_Ici_self)
  · have p:0<z:=lt_of_le_of_ne hz.1 (Ne.symm h)
    exact ((((hasDerivAt_pow 3 z).const_mul 4).mul
      (horizonY_jet (horizon_interval_disk ⟨p,hz.2⟩))).continuousAt).continuousWithinAt
theorem actual_flux_integral {z:ℝ}(hz:z∈Ioc (0:ℝ) 1):
    horizonFlux z-limitFlux=∫s in (0:ℝ)..z,fluxSource s:=by
  have I:IntervalIntegrable fluxSource volume 0 1:=
    flux_source_cont.intervalIntegrable_of_Icc zero_le_one
  have E:∫s in z..1,fluxSource s=horizonFlux 1-horizonFlux z:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [uIcc_of_le hz.2] at hs
      exact actual_horizon_zero_momentum ⟨hz.1.trans_le hs.1,hs.2⟩
    · exact I.mono_set (by rw [uIcc_of_le hz.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left hz.1.le)
  have I0:IntervalIntegrable fluxSource volume 0 z:=I.mono_set (by rw [uIcc_of_le hz.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right hz.2)
  have I1:IntervalIntegrable fluxSource volume z 1:=I.mono_set (by rw [uIcc_of_le hz.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left hz.1.le)
  have J:=intervalIntegral.integral_add_adjacent_intervals I0 I1
  rw [show horizonFlux 1=0 from horizon_flux_zero] at E
  unfold limitFlux
  linarith
theorem actual_flux_error_bound:
    ∃C:ℝ,0≤C∧∀z∈Ioc (0:ℝ) 1,|horizonFlux z-limitFlux|≤C*z:=by
  obtain ⟨C,H⟩:=IsCompact.exists_bound_of_continuousOn isCompact_Icc flux_source_cont
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz
  rw [actual_flux_integral hz,←Real.norm_eq_abs]
  have R:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=z) (C:=max C 0) (f:=fluxSource)
    (fun x hx=>by rw [uIoc_of_le hz.1.le] at hx;exact (H x ⟨hx.1.le,hx.2.trans hz.2⟩).trans (le_max_left _ _))
  simpa [abs_of_nonneg hz.1.le,mul_comm] using R
theorem flux_limit:Tendsto horizonFlux (𝓝[>] (0:ℝ)) (𝓝 limitFlux):=by
  obtain ⟨C,Cp,H⟩:=actual_flux_error_bound
  have T:Tendsto (fun z:ℝ=>C*z) (𝓝[>] 0) (𝓝 0):=by
    have J:ContinuousAt (fun z:ℝ=>C*z) 0:=by fun_prop
    simpa using J.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ T
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
  simpa using H z ⟨hz.1,hz.2.le⟩
theorem flux_log_error:
    Tendsto (fun z=>(horizonFlux z-limitFlux)*log z) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  obtain ⟨C,Cp,H⟩:=actual_flux_error_bound
  have L:Tendsto (fun z:ℝ=>z*log z) (𝓝[>] 0) (𝓝 0):=by
    simpa [mul_comm,Real.rpow_one] using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one)
  have T:=(L.abs.const_mul C)
  simp only [abs_zero,mul_zero] at T
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ T
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hz.1.le,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (H z ⟨hz.1,hz.2.le⟩) (abs_nonneg _)
#print axioms actual_flux_error_bound
#print axioms flux_limit
#print axioms flux_log_error
end AdS5CFT4.Gauge.MassThermal
