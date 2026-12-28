import AdS5CFT4.Localization.GapBorelMode
import AdS5CFT4.Localization.DGWRankBorelDictionary
/-! # Exact all-rank actual localized perturbative response as
a Borel integral with the constructed rational kernel.
The full positive half-line substitution is genuine. Every
Matsubara mode is absolutely summable by the original measured
Gaussian argument. No equality with the independent Jacobi ansatz
is used, and no instanton sector is inferred here.
-/
noncomputable section
open Real MeasureTheory Set Finset
namespace AdS5CFT4.Localization.GapBorel
open DGWThreeIBP JointHermite MassKernel

def generatedV(n:ℕ)(Z:ℝ):ℝ:=
    ∫t in Ioi (0:ℝ),generatedB n t/sqrt t*exp (-Z*t)

theorem positive_axis(n:ℕ)(Z:ℝ):
    generatedV n Z=∫r:ℝ,e Z r*generatedB n (r^2):=by
  unfold generatedV
  rw [show (fun t:ℝ↦generatedB n t/sqrt t*exp (-Z*t))=
    (fun t:ℝ↦(generatedB n t*exp (-Z*t))/sqrt t) by funext t;ring,
    DGWRankBorelDictionary.square_chart]
  have A:=integral_comp_abs (f:=fun r:ℝ↦e Z r*generatedB n (r^2))
  have E:(fun r:ℝ↦e Z |r| *generatedB n (|r|^2))=(fun r:ℝ↦e Z r*generatedB n (r^2)):=by
    funext r;unfold e;rw [sq_abs]
  change (∫r:ℝ,e Z |r| *generatedB n (|r|^2))=_ at A
  rw [E] at A
  rw [A,←integral_const_mul]
  congr 1
  funext r
  unfold e
  ring

theorem original_mode_B(n j:ℕ){Y:ℝ}(H:0 < Y):
    gapMode n j (1/(2*sqrt Y))=2*(sqrt Y/sqrt π)*generatedV n ((p j)^2*Y):=by
  rw [exact_mode n j H,positive_axis]

/-- Complete finite-N perturbative sector for every positive coupling
Y=π Imτ. The gauge side is the original actual mass-Laplacian
Gaussian measure, not a separate fitted finite polynomial. -/
theorem generated_vertical(n:ℕ){y:ℝ}(Y:0 < y):
    measuredJ n (1/(2*sqrt (π*y)))=
      2*sqrt y*∑'j,generatedV n (π*y*(p j)^2):=by
  rw [←(all_rank_modes n _).tsum_eq]
  simp_rw [original_mode_B n _ (mul_pos pi_pos Y),tsum_mul_left,sqrt_mul pi_pos.le]
  have E:(fun j:ℕ↦generatedV n ((p j)^2*(π*y)))=
      (fun j:ℕ↦generatedV n (π*y*(p j)^2)):=by
    funext j;congr 1;ring
  rw [E]
  field_simp [(sqrt_pos.2 pi_pos).ne']

theorem generated_vertical_absolute(n:ℕ){Y:ℝ}(H:0 < Y):
    Summable (fun j↦|generatedV n ((p j)^2*Y)|):=by
  have C:0 < 2*(sqrt Y/sqrt π):=by positivity
  have A:Summable (fun j↦|gapMode n j (1/(2*sqrt Y))|):=by
    simpa only [Real.norm_eq_abs] using (all_rank_modes n (1/(2*sqrt Y))).summable.norm
  have E(j:ℕ):|gapMode n j (1/(2*sqrt Y))|=2*(sqrt Y/sqrt π)* |generatedV n ((p j)^2*Y)|:=by
    rw [original_mode_B n j H,abs_mul,abs_of_pos C]
  simp_rw [E] at A
  have B:=A.mul_left (2*(sqrt Y/sqrt π))⁻¹
  simpa only [←mul_assoc,inv_mul_cancel₀ C.ne',one_mul] using B
#print axioms original_mode_B
#print axioms generated_vertical
#print axioms generated_vertical_absolute
end AdS5CFT4.Localization.GapBorel
