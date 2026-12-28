import AdS5CFT4.Moduli.SphereModeCost
import Mathlib.Analysis.Fourier.AddCircle

/-! Thermodynamic holonomy functional of a normalized eigenphase density
on ℝ/ℤ. The first mode is tested by an actual strictly positive continuous
probability density, not by choosing an arbitrary forbidden set of moments.
Classical large-N saddle approximation is distinct from a singularity of
the finite rank Gibbs trace. -/
noncomputable section
namespace AdS5CFT4.Moduli.Letters
open MeasureTheory Filter Complex
open scoped BigOperators Topology ComplexConjugate
local instance circleLength : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
abbrev C1 := AddCircle (1:ℝ)
def fourierWork (y : ℝ) (ρ : C1→ℂ) (j : ℕ) :=
  modeCost y (j+1)/(j+1)*‖AddCircle.fourierCoeff ρ (j+1)‖^2
def freeAction (y : ℝ) (ρ : C1→ℂ) := ∑' j,fourierWork y ρ j
def uniform : C1→ℂ := fun _ ↦ 1
def ripple : C1→ℂ := (fun _ : C1 ↦ (1:ℂ))+((1/4:ℂ) • (AddCircle.fourier 1 : C1→ℂ))+
  ((1/4:ℂ) • (AddCircle.fourier (-1) : C1→ℂ))

private theorem integ {f : C1→ℂ} (hf : Continuous f) : Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ripple_coeff (n : ℤ) : AddCircle.fourierCoeff ripple n =
    (if n=0 then 1 else 0)+(if n=1 then 1/4 else 0)+(if n= -1 then 1/4 else 0) := by
  have g (j : ℤ) : Integrable ((1/4:ℂ) • (AddCircle.fourier j : C1→ℂ)) AddCircle.haarAddCircle :=
    integ ((continuous_const).smul (AddCircle.fourier j).continuous)
  rw [ripple,AddCircle.fourierCoeff_add ((integrable_const _).add (g 1)) (g (-1)),
    AddCircle.fourierCoeff_add (integrable_const _) (g 1)]
  simp only [Pi.add_apply,AddCircle.fourierCoeff_const,AddCircle.fourierCoeff_const_smul,AddCircle.fourierCoeff_fourier,
    Pi.single_apply,smul_eq_mul]
  split_ifs <;> simp_all

theorem true_density :
    (∀ t,1/2≤(ripple t).re ∧ (ripple t).im=0) ∧
    (∫ t, ripple t ∂AddCircle.haarAddCircle)=1 := by
  constructor
  · intro t
    have hf : ‖AddCircle.fourier (1:ℤ) t‖=1 := Circle.norm_coe _
    have h := Complex.abs_re_le_norm (AddCircle.fourier (1:ℤ) t)
    rw [hf,abs_le] at h
    simp only [AddCircle.fourier_one] at h
    simp only [ripple,Pi.add_apply,Pi.smul_apply,smul_eq_mul,AddCircle.fourier_neg,Complex.add_re,Complex.add_im]
    norm_num [Complex.mul_re,Complex.mul_im]
    <;> linarith
  · have h := ripple_coeff 0
    simpa [AddCircle.fourierCoeff, AddCircle.fourier_zero] using h

theorem density_actions (y : ℝ) : freeAction y uniform=0 ∧ freeAction y ripple=modeCost y 1/16 := by
  have hU (j : ℕ) : fourierWork y uniform j=0 := by
    have ne : ((j:ℤ)+1)≠0 := by omega
    have hc : AddCircle.fourierCoeff uniform=Pi.single 0 (1:ℂ) := AddCircle.fourierCoeff_const _
    simp [fourierWork,hc,Pi.single_apply,ne,Ne.symm ne]
  have hp (j : ℕ) (hj : j≠0) : fourierWork y ripple j=0 := by
    have ne : ((j:ℤ)+1)≠0 := by omega
    have no : ((j:ℤ)+1)≠1 := by omega
    have nm : ((j:ℤ)+1)≠ -1 := by omega
    simp [fourierWork,ripple_coeff,ne,no,nm]
  constructor
  · simp [freeAction,hU]
  · unfold freeAction
    rw [tsum_eq_single 0 hp]
    norm_num [fourierWork,ripple_coeff]
    <;> ring

/-- Actual normalized positive densities achieve a strict decrease above
the threshold; below it the genuine uniform distribution globally minimizes
the quadratic action among densities with a convergent Fourier cost. -/
theorem holonomy_transition {y : ℝ} (hy : 0≤y) (h1 : y<1) :
    (y<yH → ∀ρ : C1→ℂ, Summable (fourierWork y ρ) → freeAction y uniform≤freeAction y ρ) ∧
    (yH<y → freeAction y ripple<freeAction y uniform) ∧
    (y=yH → freeAction y ripple=freeAction y uniform) := by
  obtain ⟨u,p⟩ := density_actions y
  refine ⟨?_,?_,?_⟩
  · intro c ρ _
    rw [u]
    apply tsum_nonneg
    intro n
    have h := all_windings_stable hy c (show 0<n+1 by omega)
    unfold fourierWork; positivity
  · intro c
    rw [p,u,first_winding]
    exact div_neg_of_neg_of_pos ((hagedorn_sign hy h1).2.2.mpr c) (by norm_num)
  · rintro rfl; rw [p,u,only_first_critical.1]; norm_num

#print axioms true_density
#print axioms holonomy_transition
end AdS5CFT4.Moduli.Letters
