import AdS5CFT4.Localization.SurfaceBendingDilation
import AdS5CFT4.Localization.SurfaceDisplacementSource
import AdS5CFT4.Localization.SurfaceClassicalStress
/-! Nonzero-residue translation source response. Reuse the actual
normalized zero-residue weighted Poisson kernel and its measured
separated flux after the new independently derived radial dilation.
The physical C_D to d1 Weyl Ward convention remains the original input. -/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBending
open SurfaceDisplacementSource
theorem dilation_limit(κ:ℝ):Tendsto (fun z:ℝ↦slope κ*z) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have C:Continuous (fun z:ℝ↦slope κ*z):=by fun_prop
    have H:Tendsto (fun z:ℝ↦slope κ*z) (𝓝 0) (𝓝 (slope κ*0)):=C.continuousAt
    simpa only [mul_zero] using H.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z Z
    exact mul_pos (slope_pos κ) Z
def source(κ z:ℝ)(w:ℂ):ℝ:=density (slope κ*z) w
theorem source_mass(κ:ℝ){z:ℝ}(Z:0<z):(∫w:ℂ,source κ z w)=1:=
  density_mass (mul_pos (slope_pos κ) Z)
theorem translated_source(κ:ℝ)(f:ℂ→ℝ)(I:Integrable f)(H:ContinuousAt f 0):
    Tendsto (fun z:ℝ↦∫w:ℂ,source κ z w*f w) (𝓝[>] 0) (𝓝 (f 0)):=
  (actual_source f I H).comp (dilation_limit κ)
theorem physical_flux(κ T:ℝ)(w:ℂ)(W:w≠0):
    Tendsto (fun z:ℝ↦T/(c κ*z^3)*deriv (fun t↦source κ t w) z) (𝓝[>] 0)
      (𝓝 (CD (T*c κ)/‖w‖^6)):=by
  have A:=(physical_response (T*c κ) w W).comp (dilation_limit κ)
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with z Z
  change 0<z at Z
  have S:=slope_pos κ
  have D:HasDerivAt (fun y↦density y w) (deriv (fun y↦density y w) (slope κ*z)) (slope κ*z):=by
    apply DifferentiableAt.hasDerivAt
    simp_rw [density_actual]
    exact ((SurfaceDisplacementKernel.dz (mul_pos S Z) w.re w.im).const_mul (2/π)).differentiableAt
  unfold source
  rw [(actual_source_derivative κ _ z _ D).deriv]
  change T*c κ/(slope κ*z)^3*deriv (fun t↦density t w) (slope κ*z)=_
  have C:0<c κ:=by unfold c;positivity
  field_simp [C.ne',S.ne',Z.ne']
  rw [←slope_sq]
  ring
theorem probe_d1(κ L T3:ℝ)(N:ℕ)(F:T3*L^4=(N:ℝ)/(2*π^2)):
    d₁ (2*π*T3*L^4*c κ)=6*N*(1+κ^2):=by
  unfold d₁ CD c
  calc _=12*π^2*(T3*L^4)*(1+κ^2):=by field_simp [pi_ne_zero] <;>ring
       _=_:=by rw [F];field_simp [pi_ne_zero] <;>ring
theorem d2_residue_match(N:ℕ)(g κ:ℝ)(β:ℂ)(G:g≠0)
    (B:‖β‖^2=g^2*N*κ^2/(4*π^2)):
    SurfaceClassicalStress.d2 (fun _:Fin 1↦1) (fun _↦β) g=6*N*κ^2:=by
  unfold SurfaceClassicalStress.d2 SurfaceClassicalStress.Q SurfaceClassicalStress.q
  simp [B]
  field_simp [G,pi_ne_zero] <;>ring
theorem displacement_stress_bridge(N:ℕ)(κ g L T3:ℝ)(β:ℂ)(G:g≠0)
    (F:T3*L^4=(N:ℝ)/(2*π^2))(B:‖β‖^2=g^2*N*κ^2/(4*π^2)):
    d₁ (2*π*T3*L^4*c κ)=6*N+SurfaceClassicalStress.d2 (fun _:Fin 1↦1) (fun _↦β) g:=by
  rw [probe_d1 κ L T3 N F,d2_residue_match N g κ β G B]
  ring
#print axioms translated_source
#print axioms physical_flux
#print axioms displacement_stress_bridge
end AdS5CFT4.Localization.SurfaceBending
