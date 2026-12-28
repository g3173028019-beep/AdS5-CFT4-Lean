import AdS5CFT4.Gauge.CoulombDiskJostSlopeUV
import AdS5CFT4.Gauge.CoulombDiskJostSpectral
/-! The true unit-source SO(4) Maxwell profile has a regular first
UV derivative. The original normalization and actual derivative
Gauss Abel limit produce cancellation of its linear UV coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Real Set Filter
open AdS5CFT4.Moduli.RGWall.Disk.CB (k kpos)
open scoped Topology
def uvProfile(κ p z:ℝ):ℂ:=
    Complex.exp ((κ:ℂ)*(z:ℂ))*phase κ p z*H p (compactCoord κ z)/uvAmp p
def uvD(κ p z:ℝ):ℂ:=
    Complex.exp ((κ:ℂ)*(z:ℂ))*phase κ p z*
      (((κ:ℂ)+2*(κ:ℂ)*(p:ℂ)*I)*H p (compactCoord κ z)-
          4*(κ:ℂ)*(compactCoord κ z:ℂ)*H1 p (compactCoord κ z))/uvAmp p
theorem actual_sqrt_exp(κ z:ℝ):Real.sqrt (Real.exp (-2*κ*z))=Real.exp (-κ*z):=by
  have E:Real.exp (-2*κ*z)=Real.exp (-κ*z)^2:=by
    rw [pow_two,←Real.exp_add];apply congrArg Real.exp;ring
  rw [E,Real.sqrt_sq (Real.exp_pos _).le]
theorem actual_uv_profile {L a z p:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(pp:0<p):
    normalizedMode L a 2 p z=uvProfile (k L a) p z:=by
  unfold normalizedMode
  rw [actual_source_factor hl ha hz,(actual_compact_weights hl ha hz).1,Real.sqrt_mul (by positivity [kpos hl ha] :0≤4*k L a*L),
      actual_sqrt_exp]
  unfold sourceAmp uvProfile
  have S:((Real.sqrt (4*k L a*L):ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity [kpos hl ha])).ne'
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  push_cast
  rw [show (-↑(k L a)*↑z:ℂ)= -((k L a:ℂ)*(z:ℂ)) by ring,Complex.exp_neg]
  field_simp [S,actual_amp_nonzero pp,Complex.exp_ne_zero] <;>ring
theorem actual_uv_jet {κ z p:ℝ}(kp:0<κ)(zp:0<z):
    HasDerivAt (uvProfile κ p) (uvD κ p z) z:=by
  have A:=(((hasDerivAt_id' z).ofReal_comp).const_mul (κ:ℂ)).cexp
  have B:=actual_phase_jet κ p z
  have C:= (actual_H_jet p (by linarith [compactCoord_pos κ z]) (compactCoord_lt kp zp)).1.scomp z (compactCoord_jet κ z)
  apply (((A.fun_mul B).fun_mul C).div_const (uvAmp p)).congr_deriv
  unfold uvD
  simp only [Function.comp_def,Complex.real_smul,one_mul,mul_one]
  push_cast
  ring
theorem actual_uv_D_limit {κ p:ℝ}(kp:0<κ)(pp:0<p):
    Tendsto (uvD κ p) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have S:=actual_compact_UV kp
  have H0: Tendsto (fun z=>H p (compactCoord κ z)) (𝓝[>] (0:ℝ)) (𝓝 (uvAmp p)):=(actual_gauss_Abel pp).comp S
  have H1: Tendsto (fun z=>CoulombDiskJost.H1 p (compactCoord κ z)) (𝓝[>] (0:ℝ)) (𝓝 (aParam*bParam p*uvAmp p)):=(actual_slope_Abel p).comp S
  have s0:Tendsto (fun z=>(compactCoord κ z:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (S.mono_right nhdsWithin_le_nhds)
  have P:ContinuousAt (phase κ p) 0:=by unfold phase;fun_prop
  have PL:=P.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
  have E:phase κ p 0=1:=by simp [phase]
  rw [E] at PL
  have R:ContinuousAt (fun z:ℝ=>Complex.exp ((κ:ℂ)*(z:ℂ))) 0:=by fun_prop
  have RL:=R.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
  simp at RL
  have C:= (H0.const_mul ((κ:ℂ)+2*(κ:ℂ)*(p:ℂ)*I)).sub ((s0.const_mul (4*(κ:ℂ))).mul H1)
  have Z:((κ:ℂ)+2*(κ:ℂ)*(p:ℂ)*I)*uvAmp p-4*(κ:ℂ)*1*(aParam*bParam p*uvAmp p)=0:=by
    unfold aParam bParam;ring
  rw [Z] at C
  have U:=((RL.mul PL).mul C).div_const (uvAmp p)
  simp only [one_mul,mul_zero,zero_div] at U
  exact U.congr (fun _=>rfl)
theorem actual_physical_uv_derivative {L a p:ℝ}(hl:0<L)(ha:0<a)(pp:0<p):
    Tendsto (deriv (normalizedMode L a 2 p)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply (actual_uv_D_limit (kpos hl ha) pp).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have E:(normalizedMode L a 2 p)=ᶠ[𝓝 z] uvProfile (k L a) p:=
    (eventually_gt_nhds hz).mono fun t ht=>actual_uv_profile hl ha ht pp
  exact ((actual_uv_jet (kpos hl ha) hz).congr_of_eventuallyEq E).deriv.symm
#print axioms actual_uv_profile
#print axioms actual_uv_jet
#print axioms actual_physical_uv_derivative
end AdS5CFT4.Gauge.CoulombDiskJost
