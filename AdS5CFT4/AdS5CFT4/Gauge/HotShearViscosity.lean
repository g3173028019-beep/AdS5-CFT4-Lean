import AdS5CFT4.Gauge.HotShearReadout

/-! # The classical N=4 plasma shear viscosity from the ordered Kubo limit

Take the absorptive part of the computed Einstein radial response, then the
UV limit at fixed nonzero frequency, then ω→0⁺. No exchange of these limits,
postulated hydrodynamic solution or universal viscosity bound is used.
Identifying this classical gravity response with the thermal SYM correlator
is the usual real-time holographic dictionary, an external physical input.
No finite-'t Hooft-coupling or finite-N result is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.HotShear
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Black ShearVolterra Real Complex Filter
open scoped Topology

def weight (L H G ω : ℝ) :=
  area L H/(16*π*G)/Complex.normSq (profile (freq L H ω) 0)

theorem ultraviolet {L H G ω : ℝ} (hL : 0<L) (hH : 0<H) (hg : 0<G) (hω : ω≠0)
    (small : ‖freq L H ω‖<1/4) :
    Tendsto (fun x : ℝ => -(responseAt L H G ω x).im/ω) (𝓝[>] 0) (𝓝 (weight L H G ω)) := by
  let s := freq L H ω
  have C : Tendsto (fun x : ℝ => profile s x) (𝓝[>] 0) (𝓝 (profile s 0)) :=
    (profile_deriv s 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D := (Complex.continuous_normSq.tendsto _).comp C
  have Z := (tendsto_const_nhds (x:=area L H/(16*π*G))).div D
    (Complex.normSq_pos.mpr (UV_nonzero small)).ne'
  apply Z.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx xo
  exact (cutoff_absorption hL hH hg hω hx xo.le small).symm

private theorem freq0 (L H : ℝ) : Tendsto (freq L H) (𝓝[>] 0) (𝓝 0) := by
  have c : Continuous (freq L H) := by unfold freq fourier; fun_prop
  simpa [freq,fourier] using (c.tendsto 0).mono_left nhdsWithin_le_nhds

theorem spectral_low_frequency (L H G : ℝ) :
    Tendsto (weight L H G) (𝓝[>] 0) (𝓝 (area L H/(16*π*G))) := by
  have U := UV_tendsto.comp (freq0 L H)
  have C := (Complex.continuous_normSq.tendsto (1:ℂ)).comp U
  have one : Complex.normSq 1 ≠ 0 := by simp
  have Z := (tendsto_const_nhds (x:=area L H/(16*π*G))).div C one
  simpa only [weight,Pi.div_def,Complex.normSq_one,div_one,Function.comp_def] using! Z

/-- Exact ordered absorptive Kubo limit of the canonical cutoff response. -/
def viscosity (L H G : ℝ) :=
  limUnder (𝓝[>] (0:ℝ)) fun ω => limUnder (𝓝[>] (0:ℝ)) fun x => -(responseAt L H G ω x).im/ω

theorem viscosity_value {L H G : ℝ} (hL : 0<L) (hH : 0<H) (hg : 0<G) :
    viscosity L H G=area L H/(16*π*G) := by
  unfold viscosity; apply Tendsto.limUnder_eq
  apply (spectral_low_frequency L H G).congr'
  have E : ∀ᶠ ω in 𝓝[>] (0:ℝ), ‖freq L H ω‖<1/4 :=
    (freq0 L H).norm.eventually (Iio_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1/4))
  filter_upwards [self_mem_nhdsWithin,E] with ω hω hs
  exact (ultraviolet hL hH hg hω.out.ne' hs).limUnder_eq.symm

theorem shear_viscosity_entropy {L H G : ℝ} (hL : 0<L) (hH : 0<H) (hg : 0<G) :
    viscosity L H G/horizonEntropy L H G=1/(4*π) := by
  rw [viscosity_value hL hH hg,horizon_entropy_exact hL hH,area]
  field_simp [hL.ne',hH.ne',hg.ne',pi_ne_zero]; ring

theorem D3_viscosity {gs α L G10 G5 H r : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hH : 0<H) (hr : 0<r) (N : ℕ)
    (quantized : magneticFiveFlux gs 1 (L^4) r = (2*π)^4*α^2*N)
    (iib : 16*π*G10 = (2*π)^7*gs^2*α^4) (reduced : EHZeroModeMatches L G10 G5) :
    viscosity L H G5 = π*(N:ℝ)^2*(hawkingT L H)^3/8 := by
  have v := shear_viscosity_entropy hL hH h5
  have nz : horizonEntropy L H G5≠0 := by rw [horizon_entropy_exact hL hH]; positivity
  have c := (div_eq_iff nz).mp v
  rw [c,D3_horizon_entropy hg hα hL h10 h5 hH hr N quantized iib reduced]
  field_simp [pi_ne_zero]; ring

#print axioms shear_viscosity_entropy
#print axioms D3_viscosity
end AdS5CFT4.Gauge.HotShear
