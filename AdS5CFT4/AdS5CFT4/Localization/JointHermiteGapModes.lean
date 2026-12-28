import AdS5CFT4.Localization.JointHermiteGap
/-! # Actual all-rank gap normalization and absolutely convergent mass modes
The true relative-coordinate marginal now permits uniform mode
summation for every finite rank, without any coefficient claim
about the independent Jacobi generating function.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
namespace AdS5CFT4.Localization.JointHermite
open MassKernel MassLaplacianKernel
def gapWeight(n:ℕ)(z:ℝ):ℝ:=(gapPolynomial (n+2)).eval z
def gapMoment(n k:ℕ):ℝ:=∫z:ℝ,z^k*gapWeight n z ∂gaussianReal 0 2
theorem gap_mass(n:ℕ):gapMoment n 0=(n+2:ℝ)*(n+1):=by
  have H:=measured_gap n (fun _↦1) measurable_const (by norm_num:0 ≤ (1:ℝ))
    (fun z↦by simp;positivity)
  rw [actual_joint_observed n (fun _↦1) (unit_admissible _)] at H
  simpa [gapMoment,gapWeight,pairKernel_mass] using H.symm
theorem gap_square_integrable(n:ℕ):
    Integrable (fun z:ℝ↦z^2*gapWeight n z) (gaussianReal 0 2):=by
  apply gap_integrable n (fun z↦z^2) (by fun_prop) (by norm_num:0 ≤ (1:ℝ))
  intro z
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith
def gapMode(n j:ℕ)(s:ℝ):ℝ:=∫z:ℝ,term j (s*z)*gapWeight n z ∂gaussianReal 0 2
theorem gap_weight_form_nonnegative(n:ℕ)(z:ℝ):0 ≤ gapWeight n z:=gap_polynomial_nonnegative _ _
theorem gap_mode_bound(n j:ℕ)(s z:ℝ):
    |term j (s*z)*gapWeight n z|≤(3*s^2*z^2*gapWeight n z)*(1/(p j)^3):=by
  rw [abs_mul,abs_of_nonneg (gap_weight_form_nonnegative n z)]
  calc
    _≤(3*(s*z)^2/(p j)^3)*gapWeight n z:=
      mul_le_mul_of_nonneg_right (DGWThreeGap.term_abs _ _) (gap_weight_form_nonnegative _ _)
    _=_:=by ring
theorem gap_mode_integrable(n j:ℕ)(s:ℝ):
    Integrable (fun z:ℝ↦term j (s*z)*gapWeight n z) (gaussianReal 0 2):=by
  have I:Integrable (fun z:ℝ↦3*s^2*z^2*gapWeight n z) (gaussianReal 0 2):=by
    exact ((gap_square_integrable n).const_mul (3*s^2)).congr
      (Filter.Eventually.of_forall (fun z↦by ring))
  have M:Measurable (term j):=by unfold term;fun_prop
  have W:Measurable (gapWeight n):=(gapPolynomial (n+2)).continuous.measurable
  apply (I.mul_const (1/(p j)^3)).mono' (((M.comp (measurable_const.mul measurable_id)).mul W).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun z↦by rw [Real.norm_eq_abs];exact gap_mode_bound n j s z)
theorem gap_mode_abs_summable(n:ℕ)(s:ℝ):Summable (fun j↦∫z:ℝ,‖term j (s*z)*gapWeight n z‖ ∂gaussianReal 0 2):=by
  let D:=fun z:ℝ↦3*s^2*z^2*gapWeight n z
  have I:Integrable D (gaussianReal 0 2):=by
    exact ((gap_square_integrable n).const_mul (3*s^2)).congr
      (Filter.Eventually.of_forall (fun z↦by unfold D;ring))
  apply ((sum_moment (by decide:1 < 3)).mul_left (∫z,D z ∂gaussianReal 0 2)).of_nonneg_of_le
    (fun _↦integral_nonneg (fun _↦norm_nonneg _))
  intro j
  rw [←integral_mul_const]
  apply integral_mono (gap_mode_integrable n j s).norm (I.mul_const _)
  intro z
  change ‖term j (s*z)*gapWeight n z‖≤D z*(1/(p j)^3)
  rw [Real.norm_eq_abs]
  exact gap_mode_bound n j s z
theorem all_rank_modes(n:ℕ)(s:ℝ):HasSum (fun j↦gapMode n j s) (measuredJ n s):=by
  have H:=hasSum_integral_of_summable_integral_norm (gap_mode_integrable n · s) (gap_mode_abs_summable n s)
  have E(z:ℝ):(∑'j:ℕ,term j (s*z)*gapWeight n z)=J (s*z)*gapWeight n z:=
    ((as_sum (s*z)).mul_right (gapWeight n z)).tsum_eq
  change HasSum (gapMode n · s) (∫z:ℝ,∑' j,term j (s*z)*gapWeight n z ∂gaussianReal 0 2) at H
  simp_rw [E] at H
  rw [actual_mass_gap]
  exact H
#print axioms gap_mass
#print axioms gap_mode_abs_summable
#print axioms all_rank_modes
end AdS5CFT4.Localization.JointHermite
