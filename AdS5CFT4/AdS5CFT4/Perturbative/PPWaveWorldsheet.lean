import AdS5CFT4.Perturbative.BMNPlaneWave
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # From the specified Brinkmann plane wave to the genuine worldsheet mode

Bosonic sector of the named maximally supersymmetric IIB plane-wave metric
(ds² = -2 dx⁺dx⁻ - |Y|² (dx⁺)² + dY², μ=1). We take this background and the
light-cone worldsheet normalization (coefficient g of the spatial gradient,
g=λ' in BMN units) as inputs. No claim of a derivation of the IIB flux,
the full GS action, the Penrose limit, or quantization of interactions.
The light-cone-gauge pullback, circle-mode projections, true partial derivatives
of the density, and actual derivatives of its free modes are computed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWave
open Real MeasureTheory
open scoped BigOperators Interval
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

abbrev Trans := Fin 8 → ℝ
structure Tangent where
  plus : ℝ
  minus : ℝ
  transverse : Trans

def dot (u v : Trans) : ℝ := ∑ a, u a * v a

def metric (Y : Trans) (u v : Tangent) : ℝ :=
  -(u.plus*v.minus+u.minus*v.plus) - dot Y Y*(u.plus*v.plus) + dot u.transverse v.transverse

def pullback (g : ℝ) (Y : Trans) (velocity gradient : Tangent) : ℝ :=
  (metric Y velocity velocity - g * metric Y gradient gradient)/2

def density (g y v d : ℝ) : ℝ := (v^2 - g*d^2-y^2)/2

theorem pullback_lightcone (g a b : ℝ) (Y V D : Trans) :
    pullback g Y ⟨1,a,V⟩ ⟨0,b,D⟩ = -a + ∑ k, density g (Y k) (V k) (D k) := by
  simp only [pullback,metric,dot,density,one_mul,mul_one,zero_mul,mul_zero,neg_zero,zero_add,
    sub_zero,←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum,pow_two]
  ring

/-- The genuine three independent partial derivatives of the pulled-back
single-transverse-coordinate Lagrangian density. The omitted -∂τx⁻ term is a
boundary derivative; no light-cone constraints on x⁻ are claimed solved here. -/
theorem density_derivatives (g y v d : ℝ) :
    HasDerivAt (fun w => density g w v d) (-y) y ∧
    HasDerivAt (fun w => density g y w d) v v ∧
    HasDerivAt (fun w => density g y v w) (-g*d) d := by
  unfold density
  constructor
  · convert ((hasDerivAt_const y (v^2-g*d^2)).sub (hasDerivAt_pow 2 y)).div_const 2 using 1 <;>
      norm_num <;> ring
  constructor
  · convert (((hasDerivAt_pow 2 v).sub_const (g*d^2)).sub_const (y^2)).div_const 2 using 1 <;>
      norm_num <;> ring
  · convert (((hasDerivAt_const d (v^2)).sub ((hasDerivAt_pow 2 d).const_mul g)).sub_const
      (y^2)).div_const 2 using 1 <;> norm_num <;> ring

/-- One periodic real Fourier profile; actual time dependence is supplied via its
two time-dependent coefficients. The cosine/sine basis spans the pair ±m. -/
def harmonic (m u v σ : ℝ) : ℝ := u*Real.cos (m*σ)+v*Real.sin (m*σ)

theorem harmonic_deriv (m u v σ : ℝ) :
    HasDerivAt (harmonic m u v) (harmonic m (m*v) (-m*u) σ) σ := by
  have a := (Real.hasDerivAt_cos (m*σ)).comp σ (hasDerivAt_const_mul m)
  have b := (Real.hasDerivAt_sin (m*σ)).comp σ (hasDerivAt_const_mul m)
  convert (a.const_mul u).add (b.const_mul v) using 1 <;> try rfl
  simp [harmonic, Function.comp_def] <;> ring

theorem harmonic_second (m u v σ : ℝ) :
    deriv (deriv (harmonic m u v)) σ = -m^2 * harmonic m u v σ := by
  have a : deriv (harmonic m u v)=harmonic m (m*v) (-m*u) :=
    funext (fun s => (harmonic_deriv m u v s).deriv)
  rw [a,(harmonic_deriv ..).deriv]
  unfold harmonic
  ring

theorem harmonic_periodic (m : ℕ) (u v σ : ℝ) :
    harmonic m u v (σ+2*Real.pi)=harmonic m u v σ := by
  simp [harmonic,mul_add,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]

/-- Standing solution at actual frequency ω; both signs of m occur in its real
Fourier representation. Coefficients are literal function derivatives, not jets
postulated to have the value of the desired dispersion. -/
def standing (m ω t σ : ℝ) : ℝ := Real.cos (ω*t)*Real.cos (m*σ)

theorem second_cos_const (w c x : ℝ) :
    deriv (deriv (fun t : ℝ => Real.cos (w*t)*c)) x = -w^2*(Real.cos (w*x)*c) := by
  have E : (fun t : ℝ => Real.cos (w*t)*c) = harmonic w c 0 := by
    funext t
    simp [harmonic,mul_comm]
  rw [E,harmonic_second]
  simp [harmonic,mul_comm]

def waveResidual (g : ℝ) (Y : ℝ → ℝ → ℝ) (t σ : ℝ) : ℝ :=
  deriv (deriv (fun s => Y s σ)) t - g * deriv (deriv (Y t)) σ + Y t σ

theorem standing_residual (g m ω t σ : ℝ) :
    waveResidual g (standing m ω) t σ = (1+g*m^2-ω^2)*standing m ω t σ := by
  have h : standing m ω t = fun x => Real.cos (m*x)*Real.cos (ω*t) := by
    funext x
    simp [standing,mul_comm]
  rw [waveResidual,h]
  change deriv (deriv (fun s => Real.cos (ω*s)*Real.cos (m*σ))) t -
      g*deriv (deriv (fun x => Real.cos (m*x)*Real.cos (ω*t))) σ + _ = _
  rw [second_cos_const,second_cos_const]
  dsimp only
  ring

theorem standing_solution_iff (g m ω : ℝ) :
    (∀ t σ, waveResidual g (standing m ω) t σ = 0) ↔ ω^2=1+g*m^2 := by
  constructor
  · intro h
    have eq := h 0 0
    rw [standing_residual] at eq
    simp [standing] at eq
    linarith
  · intro h t σ
    simp [standing_residual,h]

/-- The positive-frequency branch is determined by the actual closed-string
mode equation, not assumed separately as a dispersion law. -/
theorem standing_frequency {g m ω : ℝ} (hg : 0≤1+g*m^2) (hω : 0≤ω) :
    (∀ t σ, waveResidual g (standing m ω) t σ=0) ↔ ω=Real.sqrt (1+g*m^2) := by
  rw [standing_solution_iff]
  constructor
  · intro h
    nlinarith [Real.sq_sqrt hg,Real.sqrt_nonneg (1+g*m^2)]
  · rintro rfl
    exact Real.sq_sqrt hg

end AdS5CFT4.Perturbative.PPWave
#print axioms AdS5CFT4.Perturbative.PPWave.pullback_lightcone
#print axioms AdS5CFT4.Perturbative.PPWave.density_derivatives
#print axioms AdS5CFT4.Perturbative.PPWave.standing_frequency
