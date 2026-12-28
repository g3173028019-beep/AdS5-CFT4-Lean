import AdS5CFT4.Localization.BubbleCircle
/-! # Resolved charge two: distinguish the tensor product from the triplet
Both weights +2 and −2 survive; the resolved neutral bubbling index is 2.
A single subtraction removes the singlet for the irreducible three-dimensional
combination, in unnormalized character conventions. -/
open Real MeasureTheory Finset
open scoped BigOperators UpperHalfPlane
noncomputable section
namespace AdS5CFT4.Localization.BubbleSpectrum
open BubbleCircle InstantonRadial MagneticCircle MinusculeMagnet
theorem orbit_pair (t : ℝ) : U t+U (-t)=2*partition 2*wilsonSU 2 (2*t) := by
  rw [wilsonSU,Fin.sum_univ_two]
  have A (x : cartan 2) : 2*t*traceFree x 0=t*gap x := by linear_combination t*trace0 x
  have B (x : cartan 2) : 2*t*traceFree x 1= -t*gap x := by linear_combination t*trace1 x
  simp_rw [A,B];change U t+U (-t)=2*partition 2*((U t+U (-t))/(2*partition 2))
  field_simp [(partition_pos 2).ne']

theorem single_at {t : ℝ} (ht : 0≤t) : wilsonSU 2 (2*t)=exp (t^2)*(1+2*t^2) := by
  have H := su2_electric (sq_nonneg (2*t))
  unfold circleSU at H;simp only [Nat.cast_ofNat] at H
  rw [show 8*(2*t)^2/(4*(2:ℝ))=(2*t)^2 by ring,sqrt_sq (by positivity)] at H
  rw [H,show (2*t)^2/4=t^2 by ring,show (2*t)^2/2=2*t^2 by ring]

theorem fused_formula (τ : ℍ) : fused τ=(exp (u τ.re τ.im)*(1+2*u τ.re τ.im)+1)/2 := by
  let t := ‖z τ‖
  have g : t^2=u τ.re τ.im := phase_norm τ
  unfold fused
  rw [orbit,orbit,bubble_measured (by positivity),mul_one,mul_neg_one,orbit_pair,single_at (norm_nonneg _),phase_norm]
  field_simp [(partition_pos 2).ne'] <;>ring

def irreducible (τ : ℍ) := (4*fused τ-1)/3
theorem triplet (τ : ℍ) : irreducible τ=(2*exp (u τ.re τ.im)*(1+2*u τ.re τ.im)+1)/3 := by
  unfold irreducible;rw [fused_formula];ring

#print axioms fused_formula
#print axioms triplet
end AdS5CFT4.Localization.BubbleSpectrum
