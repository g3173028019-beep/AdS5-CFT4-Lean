import AdS5CFT4.Gauge.CartanWaveZero
import AdS5CFT4.Moduli.D3BlackThermal
/-! The weak-field zero-source CMW slope, read from the original
omitted-r Maxwell equation at the UV boundary. This is a necessary
condition for a differentiable normalizable pole family through the
actual cross-Cartan static zero mode at weak B. It does not assert
global shooting or existence of a finite-B QNM (or its attenuation).
-/
noncomputable section
namespace AdS5CFT4.Gauge.CartanWave
open Filter Complex AdS5CFT4.Moduli.Black
open scoped Topology

theorem normalizable_UV_constraint (s k c B R J:ℂ) (ρ j e:ℝ→ℂ)
    (hr:Tendsto ρ atTop (𝓝 R)) (hj:Tendsto j atTop (𝓝 J))
    (he:Tendsto e atTop (𝓝 0))
    (eqn:∀ᶠ r in atTop,s*ρ r+I*k*j r+c*B*e r=0):
    s*R+I*k*J=0:=by
  have H:=((hr.const_mul s).add (hj.const_mul (I*k))).add (he.const_mul (c*B))
  have E:=H.congr' (eqn.mono fun r h=>h)
  have Z:=tendsto_nhds_unique E tendsto_const_nhds
  simpa using Z

/-- If the boundary fields vanish, then the limit of the original
radial CS constraint is precisely ωρ=kJ (ω uses exp(-iωv)).
No anomaly source remains for a normalizable perturbation. -/
theorem normalizable_frequency_constraint (ω:ℂ) (k:ℝ) (c B R J:ℂ) (ρ j e:ℝ→ℂ)
    (hr:Tendsto ρ atTop (𝓝 R)) (hj:Tendsto j atTop (𝓝 J))
    (he:Tendsto e atTop (𝓝 0))
    (eqn:∀ᶠ r in atTop,(-I*ω)*ρ r+I*(k:ℂ)*j r+c*B*e r=0):
    ω*R=(k:ℂ)*J:=by
  have H:=normalizable_UV_constraint _ _ _ _ _ _ _ _ _ hr hj he eqn
  apply (mul_left_cancel₀ I_ne_zero)
  linear_combination -H

theorem frequency_slope (ω ρ j:ℝ→ℂ) (d:ℂ)
    (hω:HasDerivAt ω d 0) (hω0:ω 0=0)
    (hρ:DifferentiableAt ℝ ρ 0) (hj:DifferentiableAt ℝ j 0)
    (eqn:∀ᶠ k in 𝓝 (0:ℝ),ω k*ρ k=(k:ℂ)*j k):
    d*ρ 0=j 0:=by
  have D:HasDerivAt (fun k:ℝ=>ω k*ρ k-(k:ℂ)*j k) (d*ρ 0-j 0) 0:=by
    convert (hω.mul hρ.hasDerivAt).sub (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul hj.hasDerivAt) using 1
    simp [hω0]
  have Z:(fun k:ℝ=>ω k*ρ k-(k:ℂ)*j k)=ᶠ[𝓝 (0:ℝ)] fun _=>0:=
    eqn.mono fun k h=>sub_eq_zero.mpr h
  have E:=D.deriv
  rw [Z.deriv_eq,deriv_const] at E
  exact sub_eq_zero.mp E.symm

def velocity (L H B:ℝ):ℝ:=L^4*B/(2*H^2)
theorem velocity_from_T {L H g2:ℝ} (hl:0<L) (hh:0<H) (hg:0<g2) (B:ℝ):
    C L g2*B/RCurrent.chi L H g2=velocity L H B ∧
    velocity L H B=B/(2*Real.pi^2*(hawkingT L H)^2):=by
  constructor
  · unfold C RCurrent.chi velocity
    field_simp [hl.ne',hh.ne',hg.ne'] <;>ring
  · unfold velocity hawkingT
    field_simp [hl.ne',hh.ne',Real.pi_ne_zero] <;>ring

theorem cross_current_velocity {L H g2:ℝ} (hl:0<L) (hh:0<H) (hg:0<g2) (B μ:ℝ):
    ((C L g2*B*μ:ℝ):ℂ)=(velocity L H B:ℂ)*((RCurrent.chi L H g2*μ:ℝ):ℂ):=by
  push_cast
  unfold C velocity RCurrent.chi
  push_cast
  field_simp [ofReal_ne_zero.mpr hl.ne',ofReal_ne_zero.mpr hh.ne',ofReal_ne_zero.mpr hg.ne'] <;>ring

theorem two_charge_eigenvalues (d v r₁ r₂:ℂ)
    (nonzero:r₁≠0 ∨ r₂≠0)
    (E₁:d*r₁=v*r₂) (E₂:d*r₂=v*r₁):d=v ∨ d= -v:=by
  have F₁:(d^2-v^2)*r₁=0:=by linear_combination d*E₁+v*E₂
  have F₂:(d^2-v^2)*r₂=0:=by linear_combination d*E₂+v*E₁
  have D:d^2-v^2=0:=by
    rcases nonzero with h|h
    · exact (mul_eq_zero.mp F₁).resolve_right h
    · exact (mul_eq_zero.mp F₂).resolve_right h
  have P:(d-v)*(d+v)=0:=by linear_combination D
  rcases mul_eq_zero.mp P with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem two_charge_eigenvectors {d v r₁ r₂:ℂ} (hv:v≠0)
    (E:d*r₁=v*r₂):
    (d=v → r₁=r₂) ∧ (d= -v → r₁= -r₂):=by
  constructor
  · intro h
    rw [h] at E
    exact mul_left_cancel₀ hv E
  · intro h
    rw [h] at E
    apply mul_left_cancel₀ hv
    linear_combination -E

/-- A family with genuine weak-field zero-mode boundary flux has
the two independent cross-Cartan CMW characteristic slopes. The
condition on the static data is supplied by actual_horizon_UV
with the opposite chemical-potential amplitude for the longitudinal
profile. Finite-B backreaction/second-order corrections are omitted. -/
theorem weak_field_wave {L H g2 B μ₁ μ₂:ℝ} (hl:0<L) (hh:0<H) (hg:0<g2)
    (ω ρ₁ ρ₂ j₁ j₂:ℝ→ℂ) (d:ℂ)
    (hω:HasDerivAt ω d 0) (hω0:ω 0=0)
    (hρ₁:DifferentiableAt ℝ ρ₁ 0) (hρ₂:DifferentiableAt ℝ ρ₂ 0)
    (hj₁:DifferentiableAt ℝ j₁ 0) (hj₂:DifferentiableAt ℝ j₂ 0)
    (E₁:∀ᶠ k in 𝓝 (0:ℝ),ω k*ρ₁ k=(k:ℂ)*j₁ k)
    (E₂:∀ᶠ k in 𝓝 (0:ℝ),ω k*ρ₂ k=(k:ℂ)*j₂ k)
    (R₁:ρ₁ 0=((RCurrent.chi L H g2*μ₁:ℝ):ℂ))
    (R₂:ρ₂ 0=((RCurrent.chi L H g2*μ₂:ℝ):ℂ))
    (J₁:j₁ 0=((C L g2*B*μ₂:ℝ):ℂ))
    (J₂:j₂ 0=((C L g2*B*μ₁:ℝ):ℂ))
    (nz:ρ₁ 0≠0 ∨ ρ₂ 0≠0):
    d=(velocity L H B:ℝ) ∨ d= -(velocity L H B:ℝ):=by
  have A:=frequency_slope ω ρ₁ j₁ d hω hω0 hρ₁ hj₁ E₁
  have D:=frequency_slope ω ρ₂ j₂ d hω hω0 hρ₂ hj₂ E₂
  rw [J₁,cross_current_velocity hl hh hg B μ₂,←R₂] at A
  rw [J₂,cross_current_velocity hl hh hg B μ₁,←R₁] at D
  exact two_charge_eigenvalues d (velocity L H B) _ _ nz A D
#print axioms normalizable_UV_constraint
#print axioms frequency_slope
#print axioms two_charge_eigenvalues
#print axioms weak_field_wave
end AdS5CFT4.Gauge.CartanWave
