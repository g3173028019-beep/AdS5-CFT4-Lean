import AdS5CFT4.Localization.InstantonComplexSphere
import AdS5CFT4.Localization.InstantonJointShell
/-! # Exact protected angular overlaps in the original auxiliary integral
The angular coordinates paired into χ_AB are the coordinates of the D3
sphere. These equalities concern actual k=1 χ-integrals, not just labels.
The holomorphic monomials supply a family of genuine traceless harmonics,
not an assertion of completeness of the full interacting KK dictionary. -/
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.InstantonPartialWaves
open AdS5CFT4.Moduli AdS5CFT4.Protected InstantonChiSphere InstantonComplexSphere InstantonJointShell
local instance : IsFiniteMeasure sphereMeasure := inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))
def observable (a b:RoundFive.Ex) (s:FiveSphere):=RoundFive.flatPair a b (image s).val
def measured (n:ℕ) (ρ:ℝ) (F:FiveSphere→ℂ) :=
  ((normalized n ρ (fun s ↦(F s).re) (fun _ ↦1):ℝ):ℂ)+
     ((normalized n ρ (fun s ↦(F s).im) (fun _ ↦1):ℝ):ℂ)*Complex.I
theorem angular {ρ:ℝ} (h:0<ρ) (n:ℕ) (F:FiveSphere→ℂ) (HF:Integrable F sphereMeasure) :
    measured n ρ F=(π:ℂ)⁻¹^3*(∫s:FiveSphere,F s ∂sphereMeasure) := by
  unfold measured normalized
  rw [angular_exact h,angular_exact h,←integral_re_add_im HF];push_cast
  let R:ℂ:=((∫s:FiveSphere,(F s).re ∂sphereMeasure:ℝ):ℂ)
  let I':ℂ:=((∫s:FiveSphere,(F s).im ∂sphereMeasure:ℝ):ℂ)
  change R/(π:ℂ)^3+(I'/(π:ℂ)^3)*Complex.I=(π:ℂ)⁻¹^3*(R+I'*Complex.I)
  ring
theorem actual_gram {ρ:ℝ} (h:0<ρ) (n d:ℕ) (a b:RoundFive.Ex) (hab:RoundFive.deg a+RoundFive.deg b=2*d):
    measured n ρ (observable a b)=(2:ℂ)/(d+2).factorial*(if a=b then (Gaussian.multiplicity a:ℂ) else 0) := by
  have C (k:RoundFive.Ex) : Continuous (fun s:FiveSphere ↦Gaussian.wave k (fun i ↦(image s).val i)) := by
    unfold Gaussian.wave;exact continuous_finsetProd _ fun i _ ↦
      (((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal).comp image.continuous).pow _
  have H : Continuous (observable a b) := (Complex.continuous_conj.comp (C a)).mul (C b)
  rw [angular h n _ (H.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact harmonic_gram a b hab
#print axioms actual_gram
end AdS5CFT4.Localization.InstantonPartialWaves




