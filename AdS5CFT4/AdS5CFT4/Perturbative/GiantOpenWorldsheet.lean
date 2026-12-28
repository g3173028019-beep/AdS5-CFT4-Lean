import AdS5CFT4.Perturbative.BMNLightConeCharge
import AdS5CFT4.Perturbative.PPWaveCircle
import AdS5CFT4.Perturbative.PPWaveFock
/-! # Actual open-string free Dirichlet oscillator on σ∈[0,π]

Independent pp-wave metric and tension normalization are those already
derived from global AdS₅×S⁵. The two normal coordinates of the maximal
giant obey Dirichlet at both ends. The spatial extent is HALF the
closed string's; derive the light-cone momentum normalization and
integrate the actual sine profile before quantizing one oscillator.
No level-matching pair or periodic-wave charge is imported here.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantOpen
open PPWave Real intervalIntegral MvPolynomial
open scoped Interval

theorem open_totalP {α : ℝ} (hα : 0<α) (κ : ℝ)
    (Y V D : ℝ→Trans) (a b : ℝ→ℝ) :
    (∫ σ in (0:ℝ)..Real.pi, -deriv (fun x => polyakovDensity α (Y σ)
      ⟨κ,x,V σ⟩ ⟨0,b σ,D σ⟩) (a σ))=κ/(2*α) := by
  simp only [(canonical_minus_density ..).deriv,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [Real.pi_ne_zero,hα.ne']

theorem open_worldsheet_coefficient {α L Δ J κ : ℝ} (hα : 0<α) (hκ : 0<κ)
    (Y V D : ℝ→Trans) (a b : ℝ→ℝ)
    (hp : (∫ σ in (0:ℝ)..Real.pi, -deriv (fun x => polyakovDensity α (Y σ)
      ⟨κ,x,V σ⟩ ⟨0,b σ,D σ⟩) (a σ))=lightP L Δ J)
    (y v d : Trans) (u w : ℝ) :
    polyakovDensity α y ⟨κ,κ*u,rescale κ v⟩ ⟨0,w,d⟩ =
      ((2*Real.pi*α)⁻¹*κ^2)*pullback (stringGradient α L Δ J/4) y ⟨1,u,v⟩ ⟨0,w,d⟩ := by
  rw [open_totalP hα] at hp
  have h : 2*α*lightP L Δ J=κ := by rw [←hp]; field_simp
  have hn : lightP L Δ J≠0 := by intro e;rw [e,mul_zero] at h; exact hκ.ne' h.symm
  have e : 1/κ^2=stringGradient α L Δ J/4 := by
    rw [stringGradient,←h]
    field_simp [hα.ne',hn]
    ring
  rw [lighttime_density hκ,e]

/-- The actual half-interval worldsheet normal sine profile. -/
def dirichletMode (m : ℕ) (ω t σ : ℝ) := Real.cos (ω*t)*Real.sin (m*σ)

theorem normal_endpoints (m : ℕ) (ω t : ℝ) :
    dirichletMode m ω t 0=0 ∧ dirichletMode m ω t Real.pi=0 := by
  simp [dirichletMode,Real.sin_nat_mul_pi]

theorem open_residual (g : ℝ) (m : ℕ) (ω t σ : ℝ) :
    waveResidual g (dirichletMode m ω) t σ =
      (1+g*m^2-ω^2)*dirichletMode m ω t σ := by
  have E : dirichletMode m ω t=harmonic m 0 (Real.cos (ω*t)) := by
    funext s
    simp [dirichletMode,harmonic]
  unfold waveResidual
  rw [E]
  change deriv (deriv (fun s=>Real.cos (ω*s)*Real.sin ((m:ℝ)*σ))) t -
    g*deriv (deriv (harmonic m 0 (Real.cos (ω*t)))) σ + _ = _
  rw [second_cos_const,harmonic_second]
  simp [dirichletMode,harmonic]
  ring

theorem open_mode_frequency (g : ℝ) (m : ℕ) (hm : 0<m) (ω : ℝ) :
    (∀ t σ, waveResidual g (dirichletMode m ω) t σ=0) ↔ ω^2=1+g*m^2 := by
  constructor
  · intro H
    have H0:=H 0 (Real.pi/(2*m))
    have hm0 : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    rw [open_residual,dirichletMode,show (m:ℝ)*(Real.pi/(2*m))=Real.pi/2 by field_simp,
      mul_zero,Real.cos_zero,Real.sin_pi_div_two,mul_one,mul_one] at H0
    linarith
  · intro h t σ
    rw [open_residual,h,sub_self,zero_mul]

theorem half_gram (m : ℕ) (hm : m≠0) :
    (∫ s in (0:ℝ)..π, cos ((m:ℝ)*s)^2)=π/2 ∧
    (∫ s in (0:ℝ)..π, sin ((m:ℝ)*s)^2)=π/2 := by
  have h : (m:ℝ)≠0 := by exact_mod_cast hm
  have C := integral_comp_mul_left (fun x : ℝ=>cos x^2) (a:=0) (b:=π) h
  have S := integral_comp_mul_left (fun x : ℝ=>sin x^2) (a:=0) (b:=π) h
  constructor
  · rw [C,integral_cos_sq]
    simp [Real.sin_nat_mul_pi,smul_eq_mul,h]
    field_simp
  · rw [S,integral_sin_sq]
    simp [Real.sin_nat_mul_pi,smul_eq_mul,h]
    field_simp

def openL (m : ℕ) (g u du : ℝ) : ℝ :=
  (∫ σ in 0..π,density g (harmonic m 0 u σ) (harmonic m 0 du σ)
    (deriv (harmonic m 0 u) σ))/π

theorem measured_open_L (m : ℕ) (hm : m≠0) (g u du : ℝ) :
    openL m g u du=(du^2-(1+g*m^2)*u^2)/4 := by
  have D : deriv (harmonic (m:ℝ) 0 u)=harmonic m (m*u) 0 := by
    funext s
    simpa using (harmonic_deriv (m:ℝ) 0 u s).deriv
  unfold openL density
  rw [D]
  have E (σ : ℝ) :
      (harmonic (m:ℝ) 0 du σ^2-g*harmonic (m:ℝ) (m*u) 0 σ^2-harmonic (m:ℝ) 0 u σ^2)/2 =
      (du^2*Real.sin (m*σ)^2-g*(m*u)^2*Real.cos (m*σ)^2-u^2*Real.sin (m*σ)^2)/2 := by
    simp [harmonic,mul_pow]
    ring
  simp_rw [E]
  rw [integral_div,integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..),
    integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..),integral_const_mul,integral_const_mul,integral_const_mul,
    (half_gram m hm).1,(half_gram m hm).2]
  field_simp [Real.pi_ne_zero]
  ring

theorem open_legendre (m : ℕ) (hm : m≠0) (g u p : ℝ) :
    p*(2*p)-openL m g u (2*p)=p^2+(1+g*m^2)*u^2/4 := by rw [measured_open_L m hm];ring

/-- A single open-string excitation in the actual oscillator realization.
The normal-order subtraction is relative to the free vacuum; unlike
closed strings there is no physical level-matching pair. -/
theorem open_oscillator (w : ℝ) :
    quadraticHamiltonian w false (X false : Fock)-C ((w:ℂ)/2)*X false=C (w:ℂ)*X false := by
  rw [normal_ordered]
  simp [number,creation,annihilation]

#print axioms open_worldsheet_coefficient
#print axioms open_mode_frequency
#print axioms measured_open_L
#print axioms open_legendre
#print axioms open_oscillator
end AdS5CFT4.Perturbative.GiantOpen
