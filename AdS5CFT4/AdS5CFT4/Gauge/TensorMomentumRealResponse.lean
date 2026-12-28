import AdS5CFT4.Gauge.TensorMomentumRealGlobal
import AdS5CFT4.Gauge.TensorMomentumFiniteResponse
/-! Finite renormalized canonical response and exact positive
absorptive spectral density at every positive real frequency and
real spatial momentum. No continuity from the open retarded plane
is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open scoped Topology ComplexConjugate
theorem rkBoundaryCanon_finite {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    Tendsto (fun u=>(rkBoundaryPair M u).2-M.a*counterC M.e (us (narrowRealK k ω h) u)) (𝓝[>] (0:ℝ)) (𝓝 (M.a*betaC M.e+4*M.b)):=by
  have A:=(uvCanonK_finite M.lawS).const_mul M.a
  have B:=(uvCanonK_finite M.lawN).const_mul M.b
  simp only [one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one] at A B
  have E:=A.add B
  rw [mul_comm M.b 4] at E
  apply E.congr'
  filter_upwards with u
  unfold rkBoundaryPair uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
theorem rk_finite_response {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    Tendsto (fun s=>(rkNormalized M s).2-counterC M.e s) (𝓝[>] (0:ℝ)) (𝓝 (betaC M.e+4*M.b/M.a)):=by
  have E:=((rkBoundaryCanon_finite M).comp (uv_ratio_filter (narrowRealK k ω h))).const_mul M.a⁻¹
  have n:=rkSource_ne M
  have e:M.a⁻¹*(M.a*betaC M.e+4*M.b)=betaC M.e+4*M.b/M.a:=by field_simp [n] <;>ring
  rw [e] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrowRealK k ω h)))] with s (p:0<s) t
  have r:us (narrowRealK k ω h) (s/(narrowRealK k ω h).a)=s:=by unfold us;field_simp [(band_a_pos _).ne']
  unfold rkNormalized rkGlobal rkUVChart;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_snd,smul_eq_mul]
  field_simp [n] <;>ring
theorem rkBoundary_source2 {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    Tendsto (fun u=>((rkBoundaryPair M u).1-M.a)/(us (narrowRealK k ω h) u:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*alphaC M.e)):=by
  have C:=((uTensorK2_limit M.lawS).const_mul M.a).add ((uTensorK2_limit M.lawN).const_mul M.b)
  simp only [one_mul,zero_mul,mul_zero,add_zero] at C
  apply C.congr'
  filter_upwards with u
  unfold rkBoundaryPair uvPairC;simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,sub_zero];ring
theorem rkBoundary_current2 {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    Tendsto (fun u=>(us (narrowRealK k ω h) u:ℂ)^2*(rkBoundaryPair M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.a*2*alphaC M.e)):=by
  have C:=((uCanonK2_limit M.lawS).const_mul M.a).add ((uCanonK2_limit M.lawN).const_mul M.b)
  simp only [one_mul,zero_mul,mul_zero,add_zero] at C
  convert C using 1
  · funext u;unfold rkBoundaryPair uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
  · ring
theorem rkNormalized_source2 {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    Tendsto (fun s:ℝ=>((rkNormalized M s).1-1)/(s:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (alphaC M.e)):=by
  have n:=rkSource_ne M
  have F:=((rkBoundary_source2 M).comp (uv_ratio_filter (narrowRealK k ω h))).const_mul M.a⁻¹
  have e:M.a⁻¹*(M.a*alphaC M.e)=alphaC M.e:=by field_simp [n]
  rw [e] at F
  apply F.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrowRealK k ω h)))] with s (p:0<s) t
  have r:us (narrowRealK k ω h) (s/(narrowRealK k ω h).a)=s:=by unfold us;field_simp [(band_a_pos _).ne']
  unfold rkNormalized rkGlobal rkUVChart;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_fst,smul_eq_mul]
  field_simp [n,ofReal_ne_zero.mpr p.ne'] <;>ring
theorem rkNormalized_current2 {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    Tendsto (fun s:ℝ=>(s:ℂ)^2*(rkNormalized M s).2) (𝓝[>] (0:ℝ)) (𝓝 (2*alphaC M.e)):=by
  have n:=rkSource_ne M
  have E:=((rkBoundary_current2 M).comp (uv_ratio_filter (narrowRealK k ω h))).const_mul M.a⁻¹
  have e:M.a⁻¹*(M.a*2*alphaC M.e)=2*alphaC M.e:=by field_simp [n]
  rw [e] at E
  apply E.congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrowRealK k ω h)))] with s t
  have r:us (narrowRealK k ω h) (s/(narrowRealK k ω h).a)=s:=by unfold us;field_simp [(band_a_pos _).ne']
  unfold rkNormalized rkGlobal rkUVChart;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_snd,smul_eq_mul];ring
theorem actual_k_absorption {k ω:ℝ} {h:0<ω} (M:RKMatching k ω h):
    Tendsto (fun s=>(rkNormalized M s).2.im) (𝓝[>] (0:ℝ)) (𝓝 (ω/‖M.a‖^2)) ∧ 0<ω/‖M.a‖^2:=by
  have F:=rkNormalized_source2 M
  have J:=rkNormalized_current2 M
  have C: Tendsto (fun s=>conj (((rkNormalized M s).1-1)/(s:ℂ)^2)*((s:ℂ)^2*(rkNormalized M s).2))
      (𝓝[>] (0:ℝ)) (𝓝 (conj (alphaC M.e)*(2*alphaC M.e))):=
    (continuous_conj.continuousAt.tendsto.comp F).mul J
  have Z:(conj (alphaC M.e)*(2*alphaC M.e)).im=0:=by simp [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
  have R:Tendsto (fun s=>(conj (((rkNormalized M s).1-1)/(s:ℂ)^2)*((s:ℂ)^2*(rkNormalized M s).2)).im)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have H: Tendsto (fun z:ℂ=>z.im) (𝓝 (conj (alphaC M.e)*(2*alphaC M.e))) (𝓝 0):=by
      simpa only [Z] using (Complex.continuous_im.continuousAt (x:=conj (alphaC M.e)*(2*alphaC M.e))).tendsto
    exact H.comp C
  have L:=R.const_sub (ω/‖M.a‖^2)
  rw [sub_zero] at L
  constructor
  · apply L.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with s (p:0<s) t
    have E:conj (((rkNormalized M s).1-1)/(s:ℂ)^2)*((s:ℂ)^2*(rkNormalized M s).2)=workC (rkNormalized M s)-(rkNormalized M s).2:=by
      rw [map_div₀,map_pow,Complex.conj_ofReal,map_sub,map_one]
      unfold workC;field_simp [ofReal_ne_zero.mpr p.ne'] <;>ring
    rw [E,Complex.sub_im,rkNormalized_flux M ⟨p,t⟩];ring
  · exact div_pos h (pow_pos (norm_pos_iff.mpr (rkSource_ne M)) _)
theorem physical_k_absorption {L H G Ω K k ω:ℝ} (l:0<L) (b:0<H) (g:0<G) (h:0<ω)
    (physicalω:ω=Ω*L^2/H) (physicalk:k=K*L^2/H) (M:RKMatching k ω h):
    Tendsto (fun s=>spectralPrefactor L H G*(rkNormalized M s).2.im) (𝓝[>] (0:ℝ))
      (𝓝 (spectralPrefactor L H G*ω/‖M.a‖^2)) ∧ 0<spectralPrefactor L H G*ω/‖M.a‖^2:=by
  obtain ⟨C,P⟩:=actual_k_absorption M
  have k0:0<spectralPrefactor L H G:=by unfold spectralPrefactor;positivity
  refine ⟨?_,by rw [mul_div_assoc];exact mul_pos k0 P⟩
  convert C.const_mul (spectralPrefactor L H G) using 1 <;>ring
#print axioms rk_finite_response
#print axioms physical_k_absorption
end AdS5CFT4.Gauge.TensorMomentum
