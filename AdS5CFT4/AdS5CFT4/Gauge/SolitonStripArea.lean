import AdS5CFT4.Gauge.SolitonStripWidth
/-! True UV-subtracted connected-minus-cap-ended area in compact radial
coordinates. Rationalization before integration removes the common
quadratic divergence; the result is a finite continuous scaled area. -/
noncomputable section
namespace AdS5CFT4.Gauge.SolitonStrip
open Real Set MeasureTheory Filter
open scoped Interval Topology
def excessKernel(b t:ℝ):ℝ:=(1-b)*(1-t)^3/(sqrt (B b t)*(sqrt (A b t)+sqrt (B b t)))
def scaledDifference(b:ℝ):ℝ:=(∫t in (0:ℝ)..1,excessKernel b t)-(1-sqrt b)/2
theorem excess_rationalized {b t:ℝ}(hb:b∈Icc (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):
    (sqrt (A b t)/sqrt (B b t)-1)/(1-t)^3=excessKernel b t:=by
  obtain ⟨a,d,_,_⟩:=gaps hb ⟨ht.1,ht.2.le⟩
  have C:A b t-B b t=(1-b)*(1-t)^6:=by unfold A B;ring
  have p:sqrt (A b t)>0:=sqrt_pos.mpr a
  have q:sqrt (B b t)>0:=sqrt_pos.mpr d
  unfold excessKernel
  field_simp [q.ne',show sqrt (A b t)+sqrt (B b t)≠0 by positivity,sub_ne_zero.mpr ht.2.ne']
  nlinarith [sq_sqrt a.le,sq_sqrt d.le,C]
theorem actual_area_excess {a t:ℝ}(ha:1<a)(ht:t∈Ioo (0:ℝ) 1):
    (areaDensity (radius a t) (shape a (radius a t))-radius a t)*radiusD a t=
      a^2*excessKernel (bval a) t:=by
  have b:=bval_mem ha
  have R:0<radius a t:=by linarith [outside ha ht]
  have A0:=actual_gap_scale ha ht
  obtain ⟨x,y,_,_⟩:=gaps ⟨b.1.le,b.2.le⟩ ⟨ht.1,ht.2.le⟩
  rw [actual_on_shell_area ha (outside ha ht)]
  have S:sqrt (H (radius a t))=radius a t^3*sqrt (A (bval a) t):=by
    rw [A0.1,sqrt_mul (by positivity),show radius a t^6=(radius a t^3)^2 by ring,
      sqrt_sq (pow_nonneg R.le _)]
  have U:sqrt (H (radius a t)-H a)=radius a t^3*sqrt (B (bval a) t):=by
    rw [A0.2.1,sqrt_mul (by positivity),show radius a t^6=(radius a t^3)^2 by ring,
      sqrt_sq (pow_nonneg R.le _)]
  rw [S,U,←excess_rationalized ⟨b.1.le,b.2.le⟩ ht]
  unfold radiusD radius
  field_simp [show a≠0 by linarith,sub_ne_zero.mpr ht.2.ne',(sqrt_pos.mpr y).ne'] <;>ring

theorem excess_nonneg {b t:ℝ}(hb:b∈Icc (0:ℝ) 1)(ht:t∈Ioc (0:ℝ) 1):0≤excessKernel b t:=by
  unfold excessKernel
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) (pow_nonneg (sub_nonneg.mpr ht.2) 3))
    (mul_nonneg (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))

theorem excess_bound {b t:ℝ}(hb:b∈Icc (0:ℝ) 1)(ht:t∈Ioc (0:ℝ) 1):
    excessKernel b t≤kernel b t:=by
  obtain ⟨a,d,hA,_⟩:=gaps hb ht
  have D:0<sqrt (B b t):=sqrt_pos.mpr d
  have C:0<sqrt (A b t):=sqrt_pos.mpr a
  have E:sqrt (1-b)≤1:=by
    simpa using sqrt_le_sqrt (show 1-b≤1 by linarith [hb.1])
  have P:0≤1-b:=sub_nonneg.mpr hb.2
  have L:sqrt (1-b)^2=1-b:=sq_sqrt P
  have M:1-b≤sqrt (1-b):=by
    calc
      _=sqrt (1-b)^2:=L.symm
      _≤_:=by nlinarith [mul_nonneg (sqrt_nonneg (1-b)) (sub_nonneg.mpr E)]
  have U:0≤(1-t)^3:=pow_nonneg (sub_nonneg.mpr ht.2) _
  unfold excessKernel kernel
  calc
    _≤sqrt (1-b)*(1-t)^3/(sqrt (B b t)*(sqrt (A b t)+sqrt (B b t))):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right M U) (by positivity)
    _≤_:=div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [mul_nonneg (sqrt_nonneg (B b t)) (sqrt_nonneg (B b t))])
theorem excess_meas(b:ℝ):Measurable (excessKernel b):=by unfold excessKernel A B;fun_prop
theorem excess_integrable {b:ℝ}(hb:b∈Icc (0:ℝ) 1):IntervalIntegrable (excessKernel b) volume 0 1:=by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (kernel_integrable hb)).mono' (excess_meas b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (excess_nonneg hb ht)]
  exact excess_bound hb ht
theorem excess_continuous:ContinuousOn (fun b=>∫t in (0:ℝ)..1,excessKernel b t) (Icc (0:ℝ) 1):=by
  intro b hb
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  have M:∀ᶠ q:ℝ in 𝓝[Icc (0:ℝ) 1] b,AEStronglyMeasurable (excessKernel q) μ:=
    Eventually.of_forall (fun q=>(excess_meas q).aestronglyMeasurable)
  have D:∀ᶠ q:ℝ in 𝓝[Icc (0:ℝ) 1] b,∀ᵐt ∂μ,‖excessKernel q t‖≤t^(-(1/2):ℝ):=by
    filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (excess_nonneg hq ht)]
    exact (excess_bound hq ht).trans (kernel_bound hq ht)
  have I:Integrable (fun t:ℝ=>t^(-(1/2):ℝ)) μ:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp majorant_integrable
  have L:∀ᵐt ∂μ,Tendsto (fun q=>excessKernel q t) (𝓝[Icc (0:ℝ) 1] b) (𝓝 (excessKernel b t)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨a,d,_,_⟩:=gaps hb ht
    have C:ContinuousAt (fun b=>excessKernel b t) b:=by
      unfold excessKernel A B
      unfold A at a;unfold B at d
      fun_prop (disch:=positivity)
    exact C.tendsto.mono_left nhdsWithin_le_nhds
  have K:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) _ M D I L
  unfold ContinuousWithinAt
  simpa only [intervalIntegral.integral_of_le zero_le_one,μ] using K
theorem difference_continuous:ContinuousOn scaledDifference (Icc (0:ℝ) 1):=by
  unfold scaledDifference
  exact excess_continuous.sub (show ContinuousOn (fun b:ℝ=>(1-sqrt b)/2) _ by fun_prop)
theorem actual_cap_limit:scaledDifference 1=0:=by simp [scaledDifference,excessKernel]
theorem actual_gap_subtraction {a:ℝ}(ha:1<a):
    a^2*scaledDifference (bval a)=a^2*(∫t in (0:ℝ)..1,excessKernel (bval a) t)-(a^2-1)/2:=by
  have J:=sqrt_bval ha
  have R:0≤sqrt (bval a):=sqrt_nonneg _
  have S:sqrt (bval a)=1/a^2:=by
    calc
      _=sqrt (sqrt (bval a))^2:=(sq_sqrt R).symm
      _=(1/a)^2:=by rw [J]
      _=_:=by ring
  unfold scaledDifference;rw [S]
  field_simp [show a≠0 by linarith] <;>ring
#print axioms excess_rationalized
#print axioms actual_area_excess
#print axioms excess_integrable
#print axioms difference_continuous
#print axioms actual_gap_subtraction
end AdS5CFT4.Gauge.SolitonStrip
