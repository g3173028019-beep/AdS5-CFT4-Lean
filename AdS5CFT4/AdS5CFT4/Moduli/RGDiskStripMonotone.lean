import AdS5CFT4.Moduli.RGDiskStripIntegral
/-! Monotonicity and the literal radial width of the selected connected
single-turning branch. The exact maximum width and TT threshold
share the length scale 1/k. This does not rank other HRT topologies. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB.Strip
open Real Set Filter MeasureTheory
open scoped Topology Interval
theorem kernel_increasing {L a s r t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t)(ts:t<s)(sr:s<r):
    kernel L a s t<kernel L a r t:=by
  have e:=exponent_decreasing lp ap tp (show s∈Ioi t from ts) (show r∈Ioi t from ts.trans sr) sr
  have ep:0<exp (2*ratioExponent L a r t)-1:=sub_pos.mpr (one_lt_exp_iff.mpr (by
    have q:=exponential_bound lp ap tp (ts.trans sr)
    linarith [mul_pos (kpos lp ap) tp]))
  have h:exp (2*ratioExponent L a r t)-1<exp (2*ratioExponent L a s t)-1:=by
    apply sub_lt_sub_right
    exact exp_lt_exp.mpr (by linarith)
  unfold kernel
  exact one_div_lt_one_div_of_lt (sqrt_pos.mpr ep) ((sqrt_lt_sqrt_iff ep.le).mpr h)
theorem trunc_increasing {L a s r t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t)(sr:s<r):
    truncated L a s t≤truncated L a r t:=by
  by_cases h:t<s
  · unfold truncated
    rw [indicator_of_mem (show t∈Ioo 0 s from ⟨tp,h⟩),indicator_of_mem (show t∈Ioo 0 r from ⟨tp,h.trans sr⟩)]
    exact (kernel_increasing lp ap tp h sr).le
  · have z:truncated L a s t=0:=indicator_of_notMem (fun ht:t∈Ioo (0:ℝ) s=>h ht.2) _
    rw [z];exact (truncated_bound lp ap (s:=r) tp).1
theorem halfWidth_strict_for_positive {L a:ℝ}(lp:0<L)(ap:0<a):StrictMonoOn (halfWidth L a) (Ioi 0):=by
  intro s sp r rp sr
  unfold halfWidth
  rw [←sub_pos,←integral_sub (truncated_integrable lp ap r) (truncated_integrable lp ap s)]
  apply (integral_pos_iff_support_of_nonneg_ae _ ((truncated_integrable lp ap r).sub (truncated_integrable lp ap s))).mpr
  · have S:Ioo s r⊆Function.support (fun t=>truncated L a r t-truncated L a s t):=by
      intro t ht
      have p:0<t:=sp.trans ht.1
      have z:truncated L a s t=0:=indicator_of_notMem (fun h:t∈Ioo 0 s=>not_lt_of_ge ht.1.le h.2) _
      have e:truncated L a r t=kernel L a r t:=indicator_of_mem (show t∈Ioo 0 r from ⟨p,ht.2⟩) _
      change truncated L a r t-truncated L a s t≠0
      rw [e,z,sub_zero];exact (kernel_bound lp ap p ht.2).1.ne'
    have hv:0<volume.restrict (Ioi (0:ℝ)) (Ioo s r):=by
      have eq:Ioo s r∩Ioi (0:ℝ)=Ioo s r:=inter_eq_left.mpr (fun t ht=>show 0<t from (show 0<s from sp).trans ht.1)
      rw [Measure.restrict_apply measurableSet_Ioo,eq,Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr sr)
    exact hv.trans_le (measure_mono S)
  · change ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),0≤truncated L a r t-truncated L a s t
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ (fun t tp=>sub_nonneg.mpr (trunc_increasing lp ap tp sr))
theorem radial_width {L a s:ℝ}(lp:0<L)(ap:0<a)(sp:0<s):
    (∫z in (0:ℝ)..s,kernel L a s (s-z))=halfWidth L a s:=by
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,intervalIntegral.integral_of_le sp.le,
    integral_Ioc_eq_integral_Ioo,←width_agrees lp ap]
theorem physical_full_width_bound {L a s:ℝ}(lp:0<L)(ap:0<a)(sp:0<s):
    2*(∫z in (0:ℝ)..s,kernel L a s (s-z))<π*L^2/(2*a):=by
  rw [radial_width lp ap sp]
  have h:=strict_bound lp ap (s:=s)
  have e:2*(π/(4*k L a))=π*L^2/(2*a):=by unfold k;field_simp [lp.ne',ap.ne'] <;>ring
  rw [←e]
  linarith
theorem physical_full_width_limit {L a:ℝ}(lp:0<L)(ap:0<a):
    Tendsto (fun s=>2*(∫z in (0:ℝ)..s,kernel L a s (s-z))) atTop (𝓝 (π*L^2/(2*a))):=by
  have h:=(sharp_width_limit lp ap).const_mul 2
  have e:2*(π/(4*k L a))=π*L^2/(2*a):=by unfold k;field_simp [lp.ne',ap.ne'] <;>ring
  rw [e] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s sp
  rw [radial_width lp ap sp]
#print axioms halfWidth_strict_for_positive
#print axioms physical_full_width_bound
#print axioms physical_full_width_limit
end AdS5CFT4.Moduli.RGWall.Disk.CB.Strip
