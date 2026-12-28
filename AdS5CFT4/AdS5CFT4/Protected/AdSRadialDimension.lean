import AdS5CFT4.Protected.KKScalarMixing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Derive the AdS₅ mass–dimension relation from the radial metric
Static, boundary-independent profiles on the positive Poincaré radial half-line.
With radius L, |g|^{1/2}=L⁵/z⁵ and g^{zz}=z²/L², so the dimensionless operator
is z⁵ ∂z(z⁻³∂z). There is no assumption here about the full bulk dynamics,
arbitrary nonzero boundary momenta or CFT correlator normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.KK
open Filter
open scoped Topology

def radialBox (f : ℝ → ℝ) (z : ℝ) : ℝ := z^2*deriv (deriv f) z - 3*z*deriv f z

theorem divergence_radial (f : ℝ → ℝ) (z : ℝ) (hz : 0 < z)
    (hf : DifferentiableAt ℝ (deriv f) z) :
    z^5 * deriv (fun x : ℝ => (x^3)⁻¹ * deriv f x) z = radialBox f z := by
  have h := ((((hasDerivAt_id z).pow 3).inv (pow_ne_zero _ hz.ne')).mul hf.hasDerivAt).deriv
  change deriv (fun x : ℝ => (x^3)⁻¹*deriv f x) z = _ at h
  rw [radialBox,h]
  simp
  field_simp
  ring

theorem power_radial (d z : ℝ) (hz : 0 < z) :
    radialBox (fun x : ℝ => x^d) z = d*(d-4)*z^d := by
  have h : deriv (deriv (fun x : ℝ => x^d)) z = d*((d-1)*z^(d-1-1)) := by
    rw [Real.deriv_rpow_const']
    exact ((Real.hasDerivAt_rpow_const (p:=d-1) (Or.inl hz.ne')).const_mul d).deriv
  rw [radialBox, h, Real.deriv_rpow_const, Real.rpow_sub_one hz.ne' (d-1), Real.rpow_sub_one hz.ne' d]
  field_simp
  ring

theorem power_solves_iff (mass d : ℝ) :
    (∀ z > 0, radialBox (fun x : ℝ => x^d) z = mass*z^d) ↔ d*(d-4) = mass := by
  constructor
  · intro h
    simpa [power_radial _ _ one_pos] using h 1 one_pos
  · intro h z hz
    rw [power_radial _ _ hz,h]

theorem light_roots (k d : ℝ) :
    d*(d-4) = light k ↔ d=k ∨ d=4-k := by
  rw [←sub_eq_zero,show d*(d-4)-light k = (d-k)*(d-(4-k)) by unfold light; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem heavy_roots (k d : ℝ) :
    d*(d-4) = heavy k ↔ d=k+8 ∨ d= -k-4 := by
  rw [←sub_eq_zero,show d*(d-4)-heavy k = (d-(k+8))*(d-(-k-4)) by unfold heavy; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The standard AdS boundary root (d≥2) selects d=k on the light branch. For k=3
the *other algebraic exponent* is 1; no alternative boundary theory is claimed. -/
theorem standard_light_dimension (k : ℕ) (hk : 2 ≤ k) (d : ℝ) (hd : 2 ≤ d) :
    (∀ z > 0, radialBox (fun x : ℝ => x^d) z = light k * z^d) ↔ d=(k:ℝ) := by
  rw [power_solves_iff,light_roots]
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · rintro (h|h)
    · exact h
    · linarith
  exact Or.inl

theorem BF_bound (k : ℕ) :
    -4 ≤ light k ∧ (light k = -4 ↔ k=2) := by
  have h : light k+4 = ((k:ℝ)-2)^2 := by unfold light; ring
  constructor
  · nlinarith [sq_nonneg ((k:ℝ)-2)]
  constructor
  · intro h'
    have h₀ : ((k:ℝ)-2)^2=0 := by linarith
    exact_mod_cast (sub_eq_zero.mp <| (sq_eq_zero_iff.mp h₀))
  · rintro rfl
    norm_num [light]

private theorem logmode_first {z : ℝ} (hz : 0<z) :
    deriv (fun x : ℝ => x^2*Real.log x) z = 2*z*Real.log z+z := by
  have h := ((hasDerivAt_pow 2 z).mul (Real.hasDerivAt_log hz.ne')).deriv
  change deriv (fun x : ℝ => x^2*Real.log x) z = _ at h
  rw [h]
  simp
  field_simp

/-- At k=2 the indicial roots coalesce. The explicit independent logarithmic profile
solves the *actual radial equation*, not just the quadratic indicial polynomial. -/
theorem BF_log_mode (z : ℝ) (hz : 0<z) :
    radialBox (fun x : ℝ => x^2*Real.log x) z = (-4)*(z^2*Real.log z) := by
  have h : deriv (fun x : ℝ => x^2*Real.log x) =ᶠ[𝓝 z] (fun x => 2*x*Real.log x+x) := by
    filter_upwards [lt_mem_nhds hz] with x hx using logmode_first hx
  have dd := ((((hasDerivAt_id z).const_mul (2:ℝ)).mul (Real.hasDerivAt_log hz.ne')).add (hasDerivAt_id z)).deriv
  change deriv (fun x : ℝ => 2*x*Real.log x+x) z = _ at dd
  rw [radialBox, h.deriv_eq, dd, logmode_first hz]
  simp
  field_simp
  ring

end AdS5CFT4.Protected.KK
#print axioms AdS5CFT4.Protected.KK.divergence_radial
#print axioms AdS5CFT4.Protected.KK.standard_light_dimension
#print axioms AdS5CFT4.Protected.KK.BF_log_mode
