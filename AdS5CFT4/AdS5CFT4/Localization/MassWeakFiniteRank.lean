import AdS5CFT4.Localization.MassWeakRemainder
import AdS5CFT4.Localization.JointHermiteGapModes
/-! # True all-order fixed finite-rank perturbative asymptotics
At finite N, the measured eigenvalue gap has unbounded support.
Every fixed-order Taylor error nonetheless admits a true finite
Gaussian polynomial moment bound, without interchanging an
infinite Taylor sum with this unbounded measure.
-/
noncomputable section
open Real Finset Filter MeasureTheory ProbabilityTheory Polynomial
open scoped Topology NNReal
namespace AdS5CFT4.Localization.MassWeakSeries
open MassKernel MassLaplacianKernel JointHermite

theorem gaussian_poly_int(P:ℝ[X]):Integrable (fun z:ℝ↦P.eval z) (gaussianReal 0 2):=by
  have H:=integrable_finsetSum (range (P.natDegree+1))
    (fun i _↦(DGWThreeGap.power_integrable 2 i).const_mul (P.coeff i))
  apply H.congr
  filter_upwards with z
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree<P.natDegree+1 by omega)]

theorem moment_int(n d:ℕ):Integrable (fun z:ℝ↦z^d*gapWeight n z) (gaussianReal 0 2):=by
  apply (gaussian_poly_int (X^d*gapPolynomial (n+2))).congr
  filter_upwards with z
  simp [gapWeight]
theorem moment_even_nonneg(n k:ℕ):0 ≤ JointHermite.gapMoment n (2*k):=by
  unfold JointHermite.gapMoment
  apply integral_nonneg
  intro z
  have H:=gap_weight_form_nonnegative n z
  change 0 ≤ z^(2*k)*gapWeight n z
  rw [show 2*k=k*2 by omega,pow_mul]
  exact mul_nonneg (sq_nonneg _) H

def finiteCoeff(n k:ℕ)(s:ℝ):ℝ:=(-1)^k*A k*s^(2*(k+1))*MassKernel.moment (2*k+3)*JointHermite.gapMoment n (2*(k+1))
theorem coefficient_int(n k:ℕ)(s:ℝ):
    Integrable (fun z:ℝ↦seriesTerm k (s*z)*gapWeight n z) (gaussianReal 0 2):=by
  have H:=(moment_int n (2*(k+1))).const_mul ((-1)^k*A k*s^(2*(k+1))*MassKernel.moment (2*k+3))
  apply H.congr
  filter_upwards with z
  unfold seriesTerm;rw [mul_pow];ring
theorem coefficient_read(n k:ℕ)(s:ℝ):
    (∫z:ℝ,seriesTerm k (s*z)*gapWeight n z ∂gaussianReal 0 2)=finiteCoeff n k s:=by
  unfold finiteCoeff JointHermite.gapMoment
  calc
    _=∫z:ℝ,((-1)^k*A k*s^(2*(k+1))*MassKernel.moment (2*k+3))*(z^(2*(k+1))*gapWeight n z) ∂gaussianReal 0 2:=by
      apply integral_congr_ae;filter_upwards with z;unfold seriesTerm;rw [mul_pow];ring
    _=_:=by rw [integral_const_mul]

theorem J_gap_int(n:ℕ)(s:ℝ):
    Integrable (fun z:ℝ↦J (s*z)*gapWeight n z) (gaussianReal 0 2):=by
  let C:=3*s^2*MassKernel.moment 3
  have C0:0≤C:=by unfold C;have :=moment_nonneg 3;positivity
  apply gap_integrable n (fun z↦J (s*z)) (DGWThreeGap.J_measurable.comp (by fun_prop)) C0
  intro z
  calc
    _≤C*z^2:=by unfold C;convert DGWThreeGap.J_abs (s*z) using 1 <;>ring
    _≤_:=by nlinarith

theorem remainder_gap_bound(n h:ℕ)(s z:ℝ):
    |(J (s*z)-(∑k∈range (h+1),seriesTerm k (s*z)))*gapWeight n z| ≤
      (errorC h*s^(2*(h+2))*MassKernel.moment (2*h+5))*(z^(2*(h+2))*gapWeight n z):=by
  rw [abs_mul,abs_of_nonneg (gap_weight_form_nonnegative n z)]
  calc
    _≤(errorC h*(s*z)^(2*(h+2))*MassKernel.moment (2*h+5))*gapWeight n z:=
      mul_le_mul_of_nonneg_right (J_error h (s*z)) (gap_weight_form_nonnegative _ _)
    _=_:=by rw [mul_pow];ring

theorem finite_rank_error(n h:ℕ)(s:ℝ):
    |measuredJ n s-(∑k∈range (h+1),finiteCoeff n k s)| ≤
      errorC h*s^(2*(h+2))*MassKernel.moment (2*h+5)*JointHermite.gapMoment n (2*(h+2)):=by
  rw [actual_mass_gap]
  change |(∫z:ℝ,J (s*z)*gapWeight n z ∂gaussianReal 0 2)-(∑k∈range (h+1),finiteCoeff n k s)| ≤ _
  have I(k:ℕ):Integrable (fun z:ℝ↦seriesTerm k (s*z)*gapWeight n z) (gaussianReal 0 2):=coefficient_int n k s
  have H:Integrable (fun z:ℝ↦∑k∈range (h+1),seriesTerm k (s*z)*gapWeight n z) (gaussianReal 0 2):=
    integrable_finsetSum _ (fun k _↦I k)
  simp_rw [←coefficient_read n _ s,←integral_finsetSum _ (fun k _↦I k)]
  rw [←integral_sub (J_gap_int n s) H]
  have E:(fun z:ℝ↦J (s*z)*gapWeight n z-∑k∈range (h+1),seriesTerm k (s*z)*gapWeight n z)=
    (fun z:ℝ↦(J (s*z)-∑k∈range (h+1),seriesTerm k (s*z))*gapWeight n z):=by
    funext z;rw [sub_mul,sum_mul]
  rw [E]
  have D:Integrable (fun z:ℝ↦(J (s*z)-∑k∈range (h+1),seriesTerm k (s*z))*gapWeight n z) (gaussianReal 0 2):=by
    rw [←E];exact (J_gap_int n s).sub H
  apply (abs_integral_le_integral_abs).trans
  calc
    _≤∫z:ℝ,(errorC h*s^(2*(h+2))*MassKernel.moment (2*h+5))*(z^(2*(h+2))*gapWeight n z) ∂gaussianReal 0 2:=by
      apply integral_mono D.abs ((moment_int n (2*(h+2))).const_mul _)
      exact remainder_gap_bound n h s
    _=_:=by rw [integral_const_mul];rfl
#print axioms finite_rank_error
end AdS5CFT4.Localization.MassWeakSeries
