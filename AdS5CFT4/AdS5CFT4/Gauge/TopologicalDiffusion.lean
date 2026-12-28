import AdS5CFT4.Gauge.TopologicalAxionMode
import AdS5CFT4.Gauge.SKShearNoise
/-! Strong planar two-derivative N=4 topological charge noise.
The θ operator and bulk kinetic coefficient were fixed independently,
the original KG mode and momentum checked, and only then the actual
small-frequency retarded and doubled thermal kernels are reused.
The result below is the symmetrized zero-frequency, zero-momentum
diffusion coefficient of the real topological density, with the
stationary long-time variance interpretation checked separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.Topological
open Real Filter Set AdS5CFT4.Moduli.Black AdS5CFT4.Moduli
open AdS5CFT4.Gauge.HotShear AdS5CFT4.Gauge.ShearVolterra
open AdS5CFT4.Gauge.SKShear (κ thermalQ q_range κ_pos KMS_and_FDT thermFactor noiseAt)
open scoped Topology

def thetaScale(gs:ℝ):ℝ:=(gs/(2*π))^2
theorem actual_scale {L G10 G5 gs:ℝ}(lp:0<L)(g10:0<G10)(g5:0<G5)(gp:0<gs)
    (red:EHZeroModeMatches L G10 G5):
    thetaKinetic L G10 gs*(16*π*G5)=thetaScale gs:=by
  rw [true_theta_kinetic lp g10 g5 gp red,thetaScale]
  field_simp [Real.pi_ne_zero,g5.ne']

def thetaNoise(L H G10 gs ω x:ℝ):ℝ:=
  SKShear.noise (thermalQ (ω/κ L H)) (thetaResponse L H G10 gs ω x)

theorem actual_noise_scale {L H G10 G5 gs ω x:ℝ}(lp:0<L)(hp:0<H)(g10:0<G10)(g5:0<G5)(gp:0<gs)
    (wp:0<ω)(xp:0<x)(red:EHZeroModeMatches L G10 G5):
    thetaNoise L H G10 gs ω x=thetaScale gs*noiseAt L H G5 ω x:=by
  unfold thetaNoise noiseAt
  obtain ⟨q0,q1⟩:=q_range (div_pos wp (κ_pos lp hp))
  rw [same_retarded_ratio hp g5 xp,actual_scale lp g10 g5 gp red]
  rw [(KMS_and_FDT q0 q1 _).2.2,(KMS_and_FDT q0 q1 _).2.2]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  ring

theorem theta_noise_uv {L H G10 G5 gs ω:ℝ}(lp:0<L)(hp:0<H)(g10:0<G10)(g5:0<G5)(gp:0<gs)
    (wp:0<ω)(red:EHZeroModeMatches L G10 G5)
    (small:‖freq L H ω‖<1/4):
    Tendsto (thetaNoise L H G10 gs ω) (𝓝[>] 0)
      (𝓝 (thetaScale gs*(thermFactor L H ω*HotShear.weight L H G5 ω))) :=by
  apply ((SKShear.noise_uv lp hp g5 wp small).const_mul (thetaScale gs)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (actual_noise_scale lp hp g10 g5 gp wp hx.out red).symm

def thetaDiffusion(L H G10 gs:ℝ):ℝ:=
  limUnder (𝓝[>] (0:ℝ)) fun ω=>limUnder (𝓝[>] (0:ℝ)) (thetaNoise L H G10 gs ω)

theorem actual_thermal_diffusion {L H G10 G5 gs:ℝ}(lp:0<L)(hp:0<H)(g10:0<G10)(g5:0<G5)(gp:0<gs)
    (red:EHZeroModeMatches L G10 G5):
    thetaDiffusion L H G10 gs=thetaScale gs*SKShear.thermalNoise L H G5:=by
  rw [SKShear.noise_value lp hp g5,viscosity_value lp hp g5]
  unfold thetaDiffusion
  apply Tendsto.limUnder_eq
  have E:Continuous (freq L H):=by unfold freq fourier;fun_prop
  have F:Tendsto (freq L H) (𝓝[>] 0) (𝓝 0):=by
    simpa [freq,fourier] using (E.tendsto 0).mono_left nhdsWithin_le_nhds
  have smallFreq:∀ᶠ ω in 𝓝[>] (0:ℝ),‖freq L H ω‖<1/4:=
    F.norm.eventually (Iio_mem_nhds (by norm_num : ‖(0:ℂ)‖<1/4))
  apply (((SKShear.thermal_factor_limit lp hp).mul (spectral_low_frequency L H G5)).const_mul (thetaScale gs)).congr'
  filter_upwards [self_mem_nhdsWithin,smallFreq] with ω hω hs
  exact (theta_noise_uv lp hp g10 g5 gp hω.out red hs).limUnder_eq.symm

def tHooft(gs:ℝ)(N:ℕ):ℝ:=4*π*gs*N

theorem D3_CS_diffusion {gs α L G10 G5 H r:ℝ}(gp:0<gs)(ha:0<α)(lp:0<L)
    (g10:0<G10)(g5:0<G5)(hp:0<H)(rp:0<r)(N:ℕ)
    (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5):
    thetaDiffusion L H G10 gs=(tHooft gs N)^2*(hawkingT L H)^4/(256*π^3):=by
  rw [actual_thermal_diffusion lp hp g10 g5 gp red,
    SKShear.D3_noise gp ha lp g10 g5 hp rp N quantized iib red]
  unfold thetaScale tHooft
  field_simp [Real.pi_ne_zero] <;>ring

#print axioms actual_thermal_diffusion
#print axioms D3_CS_diffusion
end AdS5CFT4.Gauge.Topological
