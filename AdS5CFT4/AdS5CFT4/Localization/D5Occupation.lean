import AdS5CFT4.Localization.D5Latitude

/-! # Canonical strong-source saddle of the continuum semicircle
The occupied fraction and its energy are independent CFT-side integrals.
Minimize the true semicircle hinge functional over all chemical potentials.
A grand-canonical continuum description does not yet equate log of the
finite-rank ensemble average with an average log. -/
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace AdS5CFT4.Localization.D5Occupation
open D5Flux

def angular (a b : ℝ) (f : ℝ → ℝ) := (2/π)*(∫ θ in a..b,(sin θ)^2*f (cos θ))
def mass (θ : ℝ) := angular 0 θ (fun _ ↦ 1)
def moment (θ : ℝ) := angular 0 θ id

theorem angular_semicircle (f : ℝ → ℝ) (hf : Continuous f) :
    angular 0 π f=semicircle (fun y ↦ f (y/2)) := by
  rw [semicircle_angular _ (by fun_prop)]
  unfold angular;congr 1
  have h := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=π) (fun x ↦ (sin x)^2*f (cos x)) π
  simp only [sub_self,sub_zero,sin_pi_sub,cos_pi_sub] at h
  convert h.symm using 2 with θ
  ring_nf

theorem mass_value (θ : ℝ) : mass θ=fraction θ := by
  simp [mass,angular,fraction,integral_sin_sq];ring

theorem moment_value (θ : ℝ) : moment θ=2/(3*π)*(sin θ)^3 := by
  have h (x : ℝ) : HasDerivAt (fun t ↦ (sin t)^3/3) ((sin x)^2*cos x) x := by
    apply (((hasDerivAt_sin x).pow 3).div_const 3).congr_deriv
    ring
  unfold moment angular
  simp only [id_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h x) (by apply Continuous.intervalIntegrable;fun_prop)]
  simp;ring

def hinge (μ x : ℝ) := max (x-μ) 0
def canonical (ν μ : ℝ) := ν*μ+angular 0 π (hinge μ)

private theorem angular_congr {a b : ℝ} (hab : a≤b) {f g : ℝ → ℝ}
    (h : ∀ t∈Icc a b,f (cos t)=g (cos t)) : angular a b f=angular a b g := by
  unfold angular;congr 1;apply intervalIntegral.integral_congr;intro x hx
  rw [uIcc_of_le hab] at hx;exact congrArg (fun z : ℝ ↦ (sin x)^2*z) (h x hx)

private theorem angular_mono {a b : ℝ} (hab : a≤b) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t∈Icc a b,f (cos t)≤g (cos t)) : angular a b f≤angular a b g := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ)≤2/π)
  apply intervalIntegral.integral_mono_on hab (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop)
  intro x hx;exact mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)

private theorem angular_split (θ : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    angular 0 π f=angular 0 θ f+angular θ π f := by
  unfold angular;rw [←mul_add,intervalIntegral.integral_add_adjacent_intervals] <;>
    apply Continuous.intervalIntegrable <;> fun_prop

private theorem angular_linear (θ μ : ℝ) :
    angular 0 θ (fun x ↦ x-μ)=moment θ-mass θ*μ := by
  unfold angular moment mass angular
  simp only [mul_sub,mul_one,id_eq]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_mul_const]
  · ring
  all_goals apply Continuous.intervalIntegrable;fun_prop

theorem canonical_lower {θ : ℝ} (hθ : θ∈Icc (0:ℝ) π) (μ : ℝ) :
    moment θ≤canonical (fraction θ) μ := by
  have a := angular_mono hθ.1 (f:=fun x ↦ x-μ) (g:=hinge μ) (by fun_prop) (by unfold hinge;fun_prop)
    (fun x _ ↦ le_max_left _ _)
  have b := angular_mono hθ.2 (f:=fun _ ↦ (0:ℝ)) (g:=hinge μ) continuous_const (by unfold hinge;fun_prop)
    (fun x _ ↦ le_max_right _ _)
  rw [angular_linear,mass_value] at a
  simp [angular] at b
  rw [canonical,angular_split θ _ (by unfold hinge;fun_prop)]
  have c : 0≤angular θ π (hinge μ) := by simpa [angular] using b
  linarith

theorem canonical_exact {θ : ℝ} (hθ : θ∈Icc (0:ℝ) π) :
    canonical (fraction θ) (cos θ)=moment θ := by
  rw [canonical,angular_split θ _ (by unfold hinge;fun_prop)]
  have a : angular 0 θ (hinge (cos θ))=angular 0 θ (fun x ↦ x-cos θ) := by
    apply angular_congr hθ.1;intro x hx;unfold hinge;apply max_eq_left
    exact sub_nonneg.mpr (strictAntiOn_cos.antitoneOn ⟨hx.1,hx.2.trans hθ.2⟩ hθ hx.2)
  have b : angular θ π (hinge (cos θ))=angular θ π (fun _ ↦ 0) := by
    apply angular_congr hθ.2;intro x hx;unfold hinge;apply max_eq_right
    exact sub_nonpos.mpr (strictAntiOn_cos.antitoneOn hθ ⟨hθ.1.trans hx.1,hx.2⟩ hx.1)
  rw [a,b,angular_linear,mass_value]
  simp [angular]

#print axioms canonical_exact
#print axioms canonical_lower
end AdS5CFT4.Localization.D5Occupation
