import AdS5CFT4.Moduli.D3ShellWMass
import AdS5CFT4.Moduli.D3BIonFluxDictionary

/-! Selected actual extension of the D3 probe's angular SO(6)/SO(5)
sigma field. The five-form WZ coupling μ₃∫F₅ uses the true outward
magnetic RR density, integrated over a round S⁵ spherical cap; its
area is the previously derived genuine six-dimensional Haar direction
law. The complement with opposite orientation is another extension
of the same angular S⁴ boundary. A universal anomaly descent is
not assumed or proved by this cap computation. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWZ
open Real Set MeasureTheory
open scoped Interval ENNReal
open D3BIon (mu3)
open Probe4 (tension3)
open Multi.Shell Multi.Shell.Mass
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def magneticDensity (gs h C r:ℝ)(ω:FiveSphere):ℝ:=
  (-r^5/gs)*deriv (fun s:ℝ=>radialH h C (r • (ω:D3Transverse)+s • (ω:D3Transverse))) 0

theorem actual_uniform_density (gs h C:ℝ){r:ℝ}(rp:0<r)(ω:FiveSphere):
    magneticDensity gs h C r ω=4*C/gs:=by
  unfold magneticDensity
  rw [normal_derivative_sphere h C rp]
  field_simp [rp.ne'] <;>ring

def northCap (gs α h C r θ:ℝ)(u:FiveSphere):ℝ:=
  mu3 gs α*∫ω in coneSet θ u,magneticDensity gs h C r ω ∂sphereMeasure
def southCap (gs α h C r θ:ℝ)(u:FiveSphere):ℝ:=
  -mu3 gs α*∫ω in (coneSet θ u)ᶜ,magneticDensity gs h C r ω ∂sphereMeasure

theorem area5_value (u:FiveSphere):area5.toReal=8*π^2/3:=by
  have H:=total_area_relation u
  field_simp [pi_ne_zero] at H ⊢
  exact H.symm

theorem north_actual {gs α h C r θ:ℝ}(rp:0<r)(tp:0<θ)(tpi:θ<π)(u:FiveSphere):
    northCap gs α h C r θ u=mu3 gs α*(4*C/gs)*(8*π^2/3)*(∫t in 0..θ,sin t^4):=by
  unfold northCap
  simp_rw [actual_uniform_density gs h C rp]
  rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,cone_measure θ tp tpi u,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg tp.le (fun _ _=>by positivity)),
    area5_value u]
  ring

theorem full_extension_quantized {gs α h C r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(q:magneticFiveFlux gs h C r=(2*π)^4*α^2*N):
    mu3 gs α*magneticFiveFlux gs h C r=2*π*(N:ℝ):=by
  rw [q]
  unfold mu3 tension3
  field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring

theorem cap_quantized_formula {gs α h C r θ:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(q:magneticFiveFlux gs h C r=(2*π)^4*α^2*N)
    (tp:0<θ)(tpi:θ<π)(u:FiveSphere):
    northCap gs α h C r θ u=(16*(N:ℝ)/3)*(∫t in 0..θ,sin t^4):=by
  rw [north_actual rp tp tpi]
  rw [(quantized_flux_iff_charge gp rp h C N).mp q]
  unfold mu3 tension3
  field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring

theorem extension_difference {gs α h C r θ:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(q:magneticFiveFlux gs h C r=(2*π)^4*α^2*N)(u:FiveSphere):
    northCap gs α h C r θ u-southCap gs α h C r θ u=2*π*(N:ℝ):=by
  have I:Integrable (magneticDensity gs h C r) sphereMeasure:=by
    rw [show magneticDensity gs h C r=(fun _=>4*C/gs) from funext (actual_uniform_density gs h C rp)]
    exact integrable_const (μ:=sphereMeasure) (4*C/gs)
  have E:=integral_add_compl (coneSet_measurable θ u) I
  unfold northCap southCap
  rw [show mu3 gs α*(∫ω in coneSet θ u,magneticDensity gs h C r ω ∂sphereMeasure)-
    -mu3 gs α*(∫ω in (coneSet θ u)ᶜ,magneticDensity gs h C r ω ∂sphereMeasure) =
       mu3 gs α*((∫ω in coneSet θ u,magneticDensity gs h C r ω ∂sphereMeasure)+
       (∫ω in (coneSet θ u)ᶜ,magneticDensity gs h C r ω ∂sphereMeasure)) by ring,E]
  exact full_extension_quantized gp ap rp N q

theorem cap_variation {gs α h C r θ:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(q:magneticFiveFlux gs h C r=(2*π)^4*α^2*N)
    (tp:0<θ)(tpi:θ<π)(u:FiveSphere):
    HasDerivAt (fun t=>northCap gs α h C r t u) (16*(N:ℝ)/3*sin θ^4) θ:=by
  have J:HasDerivAt (fun t:ℝ=>∫s in 0..t,sin s^4) (sin θ^4) θ:=
    intervalIntegral.integral_hasDerivAt_right ((continuous_sin.pow 4).intervalIntegrable _ _)
      (continuous_sin.pow 4).stronglyMeasurable.stronglyMeasurableAtFilter
      (continuous_sin.pow 4).continuousAt
  apply (J.const_mul (16*(N:ℝ)/3)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds tp tpi] with t ht
  exact cap_quantized_formula gp ap rp N q ht.1 ht.2 u

theorem extension_phase_equal {gs α h C r θ:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(q:magneticFiveFlux gs h C r=(2*π)^4*α^2*N)(u:FiveSphere):
    Complex.exp (Complex.I*(northCap gs α h C r θ u:ℂ))=
      Complex.exp (Complex.I*(southCap gs α h C r θ u:ℂ)):=by
  have E:=extension_difference gp ap rp N q (θ:=θ) u
  have H:northCap gs α h C r θ u=southCap gs α h C r θ u+2*π*(N:ℝ):=by linarith
  rw [H]
  push_cast
  rw [mul_add,Complex.exp_add]
  have I:Complex.I*(2*π*(N:ℂ))=(N:ℂ)*(2*π*Complex.I):=by ring
  rw [I,Complex.exp_nat_mul_two_pi_mul_I,mul_one]

#print axioms north_actual
#print axioms cap_quantized_formula
#print axioms extension_difference
#print axioms cap_variation
#print axioms extension_phase_equal
end AdS5CFT4.Moduli.CoulombWZ
