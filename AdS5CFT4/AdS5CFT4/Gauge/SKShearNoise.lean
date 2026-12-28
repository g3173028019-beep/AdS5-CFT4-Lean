import AdS5CFT4.Gauge.SKShearFDT
/-! Ordered UV then low-frequency noise of the actual black D3 shear
mode. FDT plus the independently constructed ingoing response gives
lim_{ω→0+} S(ω)=2 η T. No exchange of UV and ω limits. -/
noncomputable section
namespace AdS5CFT4.Gauge.SKShear
open Real Filter Set AdS5CFT4.Gauge.HotShear AdS5CFT4.Gauge.ShearVolterra
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli
open scoped Topology

theorem physical_bose_T {L H ω:ℝ}(Lp:0<L)(Hp:0<H)(ωp:0<ω):
    n (thermalQ (ω/κ L H))=1/(exp (ω/hawkingT L H)-1):=by
  rw [physical_bose (div_pos ωp (κ_pos Lp Hp)),κ_temperature Lp Hp]
  have T:0<hawkingT L H:=by unfold hawkingT;positivity
  rw [show 2*π*(ω/(2*π*hawkingT L H))=ω/hawkingT L H by field_simp [Real.pi_ne_zero,T.ne']]

def thermFactor (L H ω:ℝ):ℝ:=ω*(1+2*n (thermalQ (ω/κ L H)))

theorem bose_slope {T:ℝ}(Tp:0<T):
    Tendsto (fun ω:ℝ=>(exp (ω/T)-1)/ω) (𝓝[>] 0) (𝓝 (1/T)):=by
  have D:HasDerivAt (fun ω:ℝ=>exp (ω/T)) (1/T) 0:=by
    convert ((hasDerivAt_id (0:ℝ)).div_const T).exp using 1 <;>simp
  simpa [div_eq_mul_inv,mul_comm] using D.tendsto_slope_zero_right

theorem thermal_factor_limit {L H:ℝ}(Lp:0<L)(Hp:0<H):
    Tendsto (thermFactor L H) (𝓝[>] 0) (𝓝 (2*hawkingT L H)):=by
  let T:=hawkingT L H
  have Tp:0<T:=by unfold T hawkingT;positivity
  have S:=bose_slope Tp
  have I:=S.inv₀ (by positivity:1/T≠0)
  have M:=I.const_mul (2:ℝ)
  have Z:Tendsto (fun ω:ℝ=>ω) (𝓝[>] 0) (𝓝 0):=continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have A:=Z.add M
  apply (show Tendsto (fun ω:ℝ=>ω+2*((exp (ω/T)-1)/ω)⁻¹) (𝓝[>] 0) (𝓝 (2*T)) by
    simpa [Tp.ne'] using A).congr'
  filter_upwards [self_mem_nhdsWithin] with ω (p:0<ω)
  have P:0<exp (ω/T)-1:=sub_pos.mpr (one_lt_exp_iff.mpr (div_pos p Tp))
  unfold thermFactor
  rw [physical_bose_T Lp Hp p]
  change ω+2*((exp (ω/T)-1)/ω)⁻¹=ω*(1+2*(1/(exp (ω/T)-1)))
  field_simp [P.ne',p.ne'] <;> ring

def noiseAt (L H G ω x:ℝ):ℝ:=noise (thermalQ (ω/κ L H)) (responseAt L H G ω x)

theorem noise_uv {L H G ω:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G)(ωp:0<ω)
    (small:‖freq L H ω‖<1/4):
    Tendsto (noiseAt L H G ω) (𝓝[>] 0) (𝓝 (thermFactor L H ω*AdS5CFT4.Gauge.HotShear.weight L H G ω)):=by
  have U:=(ultraviolet Lp Hp Gp ωp.ne' small).const_mul (thermFactor L H ω)
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx h1
  change thermFactor L H ω*(-(responseAt L H G ω x).im/ω)=noiseAt L H G ω x
  unfold noiseAt thermFactor
  rw [(actual_KMS_imaginary Lp Hp Gp ωp hx h1 small).2.1]
  field_simp [ωp.ne'] <;> ring

def thermalNoise(L H G:ℝ):ℝ:=
  limUnder (𝓝[>] (0:ℝ)) fun ω=>limUnder (𝓝[>] (0:ℝ)) (noiseAt L H G ω)

theorem noise_value {L H G:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G):
    thermalNoise L H G=2*hawkingT L H*viscosity L H G:=by
  rw [viscosity_value Lp Hp Gp]
  unfold thermalNoise
  apply Tendsto.limUnder_eq
  have E:Continuous (freq L H):=by unfold freq fourier;fun_prop
  have F:Tendsto (freq L H) (𝓝[>] 0) (𝓝 0):=by
    simpa [freq,fourier] using (E.tendsto 0).mono_left nhdsWithin_le_nhds
  have smallFreq:∀ᶠ ω in 𝓝[>] (0:ℝ),‖freq L H ω‖<1/4:=
    F.norm.eventually (Iio_mem_nhds (by norm_num : ‖(0:ℂ)‖<1/4))
  apply ((thermal_factor_limit Lp Hp).mul (spectral_low_frequency L H G)).congr'
  filter_upwards [self_mem_nhdsWithin,smallFreq] with ω hω hs
  exact (noise_uv Lp Hp Gp hω.out hs).limUnder_eq.symm

theorem D3_noise {gs α L G10 G5 H r:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)
    (h10:0<G10)(h5:0<G5)(hH:0<H)(hr:0<r)(N:ℕ)
    (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(reduced:EHZeroModeMatches L G10 G5):
    thermalNoise L H G5=π*(N:ℝ)^2*(hawkingT L H)^4/4:=by
  rw [noise_value hL hH h5,D3_viscosity hg ha hL h10 h5 hH hr N quantized iib reduced]
  ring
#print axioms thermal_factor_limit
#print axioms noise_value
#print axioms D3_noise
end AdS5CFT4.Gauge.SKShear
