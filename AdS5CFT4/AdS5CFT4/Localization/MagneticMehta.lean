import AdS5CFT4.Localization.MagneticAlternant
import AdS5CFT4.Localization.Center
/-! # Magnetic Gauss measure versus real electric Cameron–Martin shift
Comparing the conjugate northern/southern root determinants to the
ordinary real Weyl density is an exact integrated norm identity at any
rank. Their local densities differ. -/
open Finset MeasureTheory Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.MagneticMehta
open MagneticAlternant
def weight {N : ℕ} (B : cartan N) (z : ℂ) := ∫x,Complex.normSq (A B z x) ∂gaussianCartan N

theorem reflected {N : ℕ} (B : cartan N) (z : ℂ) (x : cartan N) :
    A B (conj z) x=conj (A B z x) := by
  simp [A,Matrix.det_vandermonde,map_prod,map_sub,map_add,map_mul]
theorem positive_pair {N : ℕ} (B : cartan N) (z : ℂ) : W B z (conj z)=(weight B z:ℂ) := by
  unfold W weight;rw [←integral_complex_ofReal];apply integral_congr_ae
  filter_upwards with x;rw [reflected,Complex.mul_conj]

theorem real_A {N : ℕ} (B : cartan N) (r : ℝ) (x : cartan N) :
    A B r x=((vandermonde (fun i ↦x i+r*B i)).det:ℂ) := by
  simp [A,Matrix.det_vandermonde,Complex.ofReal_prod,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
theorem real_weight {N : ℕ} (B : cartan N) (r : ℝ) :
    weight B r=translatedWeyl (fun i ↦r*B i) := by
  unfold weight translatedWeyl;apply integral_congr_ae;filter_upwards with x
  rw [real_A,Complex.normSq_ofReal,weylWeight,pow_two]

/-- The nontrivial equality of the two Gaussian integrals. -/
theorem radial_weight {N : ℕ} (B : cartan N) (z : ℂ) : weight B z=translatedWeyl (fun i ↦‖z‖*B i) := by
  rw [←real_weight]
  by_cases hz : z=0
  · simp [hz]
  have non := (norm_pos_iff.2 hz).ne'
  have nc : (‖z‖:ℂ)≠0 := by exact_mod_cast non
  let s := z/(‖z‖:ℂ)
  let t := (conj z)/(‖z‖:ℂ)
  have st : s*t=1 := by unfold s t;rw [div_mul_div_comm,Complex.mul_conj'];push_cast;field_simp [nc] <;>ring
  have P := balanced B (‖z‖:ℂ) (‖z‖:ℂ) s t st
  rw [show s*(‖z‖:ℂ)=z from div_mul_cancel₀ _ nc,show t*(‖z‖:ℂ)=conj z from div_mul_cancel₀ _ nc,positive_pair] at P
  rw [show W B (‖z‖:ℂ) (‖z‖:ℂ)=(weight B (‖z‖:ℂ):ℂ) by simpa using positive_pair B (‖z‖:ℂ)] at P
  exact_mod_cast P

/-- An arbitrary highest weight here gives ONE unscreened sector, not a
full magnetic loop when monopole bubbling contributes. -/
def unscreened {N : ℕ} (B : cartan N) (z : ℂ) :=
  Real.exp (∑i,‖z‖^2*(B i)^2/2)*weight B z
theorem measured {N : ℕ} (B : cartan N) (z : ℂ) :
    unscreened B z=sourceIntegral (fun i ↦‖z‖*B i) := by
  unfold unscreened;rw [radial_weight,sourceIntegral_completed_square];simp_rw [mul_pow]

#print axioms radial_weight
#print axioms measured
end AdS5CFT4.Localization.MagneticMehta
