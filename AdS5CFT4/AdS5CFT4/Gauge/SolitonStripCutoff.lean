import AdS5CFT4.Gauge.SolitonStripArea
/-! Common physical radial UV cutoff for both candidate surfaces.
The connected sheet uses its signed half starting at the turn; the
disconnected cap-ended sheet has exactly integral ∫r dr. -/
noncomputable section
namespace AdS5CFT4.Gauge.SolitonStrip
open Real Set MeasureTheory Filter
open scoped Interval Topology
def connectedHalf(a t:ℝ):ℝ:=
  ∫x in (0:ℝ)..t,areaDensity (radius a x) (shape a (radius a x))*radiusD a x
def disconnectedHalf(r:ℝ):ℝ:=∫x in (1:ℝ)..r,x
theorem actual_disconnected(r:ℝ):disconnectedHalf r=(r^2-1)/2:=by
  unfold disconnectedHalf
  rw [integral_id]
  ring
theorem radial_primitive {a t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t=>radius a t^2/2) (radius a t*radiusD a t) t:=by
  have D:=((radius_jet (a:=a) ht).pow 2).div_const 2
  convert D using 1
  <;>ring
theorem actual_common_cutoff {a t:ℝ}(ha:1<a)(ht:t∈Ioo (0:ℝ) 1):
    connectedHalf a t-disconnectedHalf (radius a t)=
      a^2*(∫x in (0:ℝ)..t,excessKernel (bval a) x)-(a^2-1)/2:=by
  have b:=bval_mem ha
  have C:ContinuousOn (fun x=>radius a x^2/2) (Icc (0:ℝ) t):=by
    unfold radius
    have N(x:ℝ)(hx:x∈Icc (0:ℝ) t):1-x≠0:=sub_ne_zero.mpr (hx.2.trans_lt ht.2).ne'
    exact (((continuousOn_const.div (continuousOn_const.sub continuousOn_id) N).pow 2).div_const 2)
  have R:ContinuousOn (fun x=>radius a x*radiusD a x) (Icc (0:ℝ) t):=by
    unfold radius radiusD
    have N(x:ℝ)(hx:x∈Icc (0:ℝ) t):1-x≠0:=sub_ne_zero.mpr (hx.2.trans_lt ht.2).ne'
    have C:ContinuousOn (fun x:ℝ=>1-x) (Icc (0:ℝ) t):=continuousOn_const.sub continuousOn_id
    exact (continuousOn_const.div C N).mul (continuousOn_const.div (C.pow 2) (fun x hx=>by change (1-x)^2≠0;exact pow_ne_zero 2 (N x hx)))
  have F:IntervalIntegrable (fun x=>radius a x*radiusD a x) volume 0 t:=R.intervalIntegrable_of_Icc ht.1.le
  have J:IntervalIntegrable (excessKernel (bval a)) volume 0 t:=
    (excess_integrable ⟨b.1.le,b.2.le⟩).mono_set (by
      rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right ht.2.le)
  have G:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le C
    (fun x hx=>radial_primitive (a:=a) ⟨hx.1,hx.2.trans ht.2⟩)
    F
  unfold connectedHalf
  rw [intervalIntegral.integral_congr_Ioo_of_le ht.1.le (g:=fun x=>a^2*excessKernel (bval a) x+radius a x*radiusD a x)]
  · rw [intervalIntegral.integral_add (J.const_mul _) F,intervalIntegral.integral_const_mul,G,actual_disconnected]
    simp [radius] <;>ring
  · intro x hx
    have E:=actual_area_excess ha ⟨hx.1,hx.2.trans ht.2⟩
    linear_combination E

theorem physical_difference_limit {a:ℝ}(ha:1<a):
    Tendsto (fun t=>connectedHalf a t-disconnectedHalf (radius a t))
      (𝓝[<] (1:ℝ)) (𝓝 (a^2*scaledDifference (bval a))):=by
  have b:=bval_mem ha
  have I:=excess_integrable ⟨b.1.le,b.2.le⟩
  have C:ContinuousOn (fun t:ℝ=>∫x in (0:ℝ)..t,excessKernel (bval a) x) (Icc (0:ℝ) 1):=by
    have J:IntegrableOn (excessKernel (bval a)) (uIcc (0:ℝ) 1):=by
      rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioc]
      exact I.1
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval J
  have L:Tendsto (fun t:ℝ=>∫x in (0:ℝ)..t,excessKernel (bval a) x) (𝓝[<] (1:ℝ))
      (𝓝 (∫x in (0:ℝ)..1,excessKernel (bval a) x)):=by
    have H:𝓝[<] (1:ℝ)≤𝓝[Icc (0:ℝ) 1] (1:ℝ):=by
      rw [←nhdsWithin_Ioo_eq_nhdsLT (show (0:ℝ)<1 by norm_num)]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    exact (C 1 (show (1:ℝ)∈Icc (0:ℝ) 1 by constructor <;>norm_num)).tendsto.mono_left H
  rw [actual_gap_subtraction ha]
  apply ((L.const_mul (a^2)).sub_const ((a^2-1)/2)).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
  exact (actual_common_cutoff ha ht).symm
#print axioms actual_common_cutoff
#print axioms physical_difference_limit
end AdS5CFT4.Gauge.SolitonStrip
