import AdS5CFT4.Gauge.ShearEuclOptical
import AdS5CFT4.Gauge.ShearSpectralSameCutoff
/-! Actual source-normalized endpoint asymptotics sufficient to prove
finite relative action. Only the leading source coefficient is needed;
the logarithmic divergence is not thrown away by a guessed bound. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter MeasureTheory RealFrequency
open scoped Topology
theorem optR_ir {Q:ℝ} (h:0<Q):Tendsto (optR Q) atTop (𝓝[<] (1:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  have A:∀ᶠ x:ℝ in atTop,optR Q x∈Ioo (0:ℝ) 1:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x p;exact optR_pos h p
  refine ⟨?_, A.mono fun _ z=>z.2⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    let b:=max (1/2) ((1+a)/2)
    have bp:b∈Ioo (0:ℝ) 1:=⟨lt_of_lt_of_le (by norm_num) (le_max_left ..),max_lt (by norm_num) (by linarith)⟩
    filter_upwards [A,eventually_gt_atTop (Q*T b)] with x p X
    have E:Q* T (optR Q x)=x:=by
      have xp:0<x:=lt_of_lt_of_le (mul_pos h (bp.1.trans_le (T_ge bp))) X.le
      unfold optR;rw [(inverse_spec (div_pos xp h)).2];field_simp [h.ne']
    have lt:T b<T (optR Q x):=lt_of_mul_lt_mul_left (by rwa [E]) h.le
    exact (lt_of_lt_of_le (by linarith : a<(1+a)/2) (le_max_right ..)).trans ((T_strict.lt_iff_lt bp p).mp lt)
  · intro a ha;exact A.mono fun x p=>p.2.trans ha
theorem optR_scale {Q:ℝ} (h:0<Q):
    Tendsto (fun x=>optR Q x/x) (𝓝[>] (0:ℝ)) (𝓝 (1/Q)):=by
  have C:=(ratio_limits.1.comp (fixed_inverse_zero h)).div_const Q
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with x (p:0<x)
  unfold optR;simp only [Function.comp_apply];rw [(inverse_spec (div_pos p h)).2]
  field_simp [p.ne',h.ne'] <;>ring
theorem normalizedE_source2 {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (fun s=>((normalizedE M s).1-1)/(s:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (-(alpha Q:ℂ))):=by
  have A:=((boundary_sourceE2 M).comp (uv_ratio_filter (narrow Q h))).const_mul M.a⁻¹
  have n:=euclidean_source_ne M
  rw [←mul_assoc,inv_mul_cancel₀ n,one_mul] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrow Q h)))] with s p t
  have r:us (narrow Q h) (s/(narrow Q h).a)=s:=by unfold us;field_simp [(band_a_pos _).ne']
  unfold normalizedE globalFieldE uvChartE;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_fst,smul_eq_mul]
  field_simp [n,ofReal_ne_zero.mpr p.ne'] <;>ring
theorem normalizedE_current2 {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (fun s:ℝ=>(s:ℂ)^2*(normalizedE M s).2) (𝓝[>] (0:ℝ)) (𝓝 (-2*(alpha Q:ℂ))):=by
  have A:=((boundary_canon2E M).comp (uv_ratio_filter (narrow Q h))).const_mul M.a⁻¹
  have n:=euclidean_source_ne M
  rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ n,one_mul] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrow Q h)))] with s p t
  have r:us (narrow Q h) (s/(narrow Q h).a)=s:=by unfold us;field_simp [(band_a_pos _).ne']
  unfold normalizedE globalFieldE uvChartE;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_snd,smul_eq_mul];ring
theorem field_uv {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (optField M) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have A:=(normalizedE_source M).comp (fixed_inverse_zero h)
  exact continuous_re.continuousAt.tendsto.comp A
theorem field_uv2 {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (fun x=>(optField M x-1)/x^2) (𝓝[>] (0:ℝ)) (𝓝 (-1/4)):=by
  have A:=(normalizedE_source2 M).comp (fixed_inverse_zero h)
  have R:Tendsto (fun s=>(((normalizedE M (optR Q s)).1-1)/(optR Q s:ℂ)^2).re) (𝓝[>] (0:ℝ)) (𝓝 (-alpha Q)):=by
    have B:=continuous_re.continuousAt.tendsto.comp A
    exact B
  have C:=((optR_scale h).pow 2).mul R
  have e:(1/Q)^2*(-alpha Q)=-1/4:=by unfold alpha;field_simp [h.ne'] <;>ring
  rw [e] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with x (p:0<x)
  have s:=optR_pos h p
  unfold optField
  have A:((optR Q x:ℂ)^2)=((optR Q x)^2:ℝ):=by push_cast <;>rfl
  rw [A,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re]
  field_simp [p.ne',s.1.ne'] <;>ring
theorem current_uv2 {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (fun x=>x^2*optCurrent M x) (𝓝[>] (0:ℝ)) (𝓝 (-1/2)):=by
  have A:=(normalizedE_current2 M).comp (fixed_inverse_zero h)
  have R:Tendsto (fun s=>((optR Q s:ℂ)^2*(normalizedE M (optR Q s)).2).re) (𝓝[>] (0:ℝ)) (𝓝 (-2*alpha Q)):=by
    have B:=continuous_re.continuousAt.tendsto.comp A
    have e:((-2:ℂ)*(alpha Q:ℂ)).re= -2*alpha Q:=by norm_num [Complex.mul_re]
    change Tendsto (fun s=>((optR Q s:ℂ)^2*(normalizedE M (optR Q s)).2).re) (𝓝[>] 0) (𝓝 (((-2:ℂ)*(alpha Q:ℂ)).re)) at B
    rw [e] at B;exact B
  have C:=(((optR_scale h).inv₀ (one_div_ne_zero h.ne')).pow 2).mul R |>.div_const (Q^4)
  have e:((1/Q)⁻¹)^2*(-2*alpha Q)/Q^4=-1/2:=by unfold alpha;field_simp [h.ne'] <;>ring
  rw [e] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with x (p:0<x)
  have s:=optR_pos h p
  have A:((optR Q x:ℂ)^2)=((optR Q x)^2:ℝ):=by push_cast <;>rfl
  unfold optCurrent
  rw [A,Complex.mul_re];simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp [p.ne',s.1.ne',h.ne'] <;>ring
theorem actual_ir {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (optField M) atTop (𝓝 0) ∧ Tendsto (optCurrent M) atTop (𝓝 0):=by
  obtain ⟨A,B⟩:=horizon_decay h M
  have A':=(A.const_mul M.a⁻¹).comp (optR_ir h)
  have B':=(B.const_mul M.a⁻¹).comp (optR_ir h)
  simp only [mul_zero] at A' B'
  have R:Tendsto (fun z:ℂ=>z.re) (𝓝 0) (𝓝 0):=by simpa only [Complex.zero_re] using (continuous_re.continuousAt (x:=(0:ℂ))).tendsto
  have F:=R.comp A'
  have J:=(R.comp B').div_const (Q^4)
  simp only [zero_div] at J
  exact ⟨F,J⟩
#print axioms field_uv2
#print axioms current_uv2
#print axioms actual_ir
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

