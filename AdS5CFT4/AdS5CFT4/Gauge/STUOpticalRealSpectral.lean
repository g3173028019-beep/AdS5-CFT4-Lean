import AdS5CFT4.Gauge.STUOpticalRealFlux
import AdS5CFT4.Gauge.STUOpticalRealUVRate
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators ComplexConjugate

theorem opt_real_power_uv{Q:Charge}{h ω:ℝ}(m:EFMode Q h (STUOptical.freq ω))(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(D:OpticalUVData (canonical m hp qp temp)):
    Tendsto (optRealPower m) (𝓝[>] (0:ℝ)) (𝓝 ((∑i:Fin 3,conj (D.src i)*D.resp i).im)):=by
  let s:=STUOptical.freq ω
  have C (i:Fin 3):Tendsto (fun u=>(conj (m.a u i)*efMomentum Q h s m.a m.da u i).im)
      (𝓝[>] (0:ℝ)) (𝓝 ((conj (D.src i)*D.resp i).im)):=by
    have A:=(Complex.continuous_conj.continuousAt.tendsto.comp (optical_actual_ef_source m hp qp temp D i)).mul (optical_actual_ef_finite m hp qp temp D i)
    have B:=(Complex.continuous_conj.continuousAt.tendsto.comp (opt_ef_uv_source_log_rate m hp qp temp D i)).mul_const (s^2*D.src i)
    simp only [map_zero,zero_mul] at B
    have E:=Complex.continuous_im.continuousAt.tendsto.comp (A.add B)
    simp only [add_zero] at E
    apply E.congr
    intro u
    change (conj (m.a u i)*(efMomentum Q h s m.a m.da u i-Real.log u • (s^2*D.src i))+
      conj (Real.log u • (m.a u i-D.src i))*(s^2*D.src i)).im=(conj (m.a u i)*efMomentum Q h s m.a m.da u i).im
    unfold s STUOptical.freq
    simp [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,pow_two]
    ring
  have R:=((C 0).add (C 1)).add (C 2)
  unfold optRealPower
  simpa only [Fin.sum_univ_three,Complex.add_im,Pi.add_apply] using R

theorem actual_real_spectral_power{Q:Charge}{h ω:ℝ}{c:CVec}(U:Ingoing Q h (STUOptical.freq ω) c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(D:OpticalUVData (canonical (ingoingEF U hp qp temp) hp qp temp)):
    (∑i:Fin 3,conj (D.src i)*D.resp i).im= -ω*optHorizonAbs Q h c:=by
  let m:=ingoingEF U hp qp temp
  let u:ℝ:=1/2
  have hu:u∈exterior:=by unfold u exterior;norm_num
  have A:Tendsto (optRealPower m) (𝓝[>] (0:ℝ)) (𝓝 (optRealPower m u)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact opt_real_power_const m hp qp temp hu ht
  have B:Tendsto (optRealPower m) (𝓝[<] (1:ℝ)) (𝓝 (optRealPower m u)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
    exact opt_real_power_const m hp qp temp hu ht
  exact (tendsto_nhds_unique (opt_real_power_uv m hp qp temp D) A).trans (tendsto_nhds_unique B (opt_real_horizon_power U hp qp temp))

theorem actual_real_absorption{Q:Charge}{h ω G:ℝ}{c:CVec}(U:Ingoing Q h (STUOptical.freq ω) c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(wn:ω≠0)(gp:0<G)
    (D:OpticalUVData (canonical (ingoingEF U hp qp temp) hp qp temp)):
    -(∑i:Fin 3,conj (D.src i)*D.resp i).im/(16*Real.pi*G*ω)=optHorizonAbs Q h c/(16*Real.pi*G)∧
    0≤optHorizonAbs Q h c/(16*Real.pi*G)∧(c≠0→0<optHorizonAbs Q h c/(16*Real.pi*G)):=by
  constructor
  · rw [actual_real_spectral_power U hp qp temp D]
    field_simp [wn,gp.ne',Real.pi_ne_zero]
  · constructor
    · exact div_nonneg (opt_horizon_abs_nonneg hp qp c) (by positivity)
    · intro cn
      have P:0<optHorizonAbs Q h c:=lt_of_le_of_ne (opt_horizon_abs_nonneg hp qp c) (fun e=>cn (opt_horizon_abs_zero hp qp e.symm))
      exact div_pos P (by positivity)
#print axioms opt_real_power_uv
#print axioms actual_real_spectral_power
#print axioms actual_real_absorption
end AdS5CFT4.Gauge.STUOpticalAll
