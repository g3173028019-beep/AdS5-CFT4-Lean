import AdS5CFT4.Localization.OneBoxMassPolynomialMeasure
import AdS5CFT4.Localization.MassLocalSigned
import AdS5CFT4.Localization.MassWilsonCircle

/-! The original one-box real massive coefficient with a normalized
circular Wilson insertion. Integrate the physical noncompact Gaussian
Weyl measure, with the actual massive Barnes determinant included.
Collision poles cancel in the complete colour sum; finite subset
coefficients allow actual integration and differentiation.
-/
noncomputable section
open Real MeasureTheory Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.OneBox
open MassLocal MassLinear MassAction MassWilson MassHessian

def subsetTest {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ)
    (S : Finset (Fin N)) (H : S.Nonempty) : MassLocal.Signed N where
  f := fun x ↦ traceCircle b t x*subsetIntegral (scaled s x) S
  meas := (trace_meas b t).mul ((subset_joint_meas S).comp (by unfold scaled;fun_prop))
  cap := Real.pi
  slope := 2*|t|
  cap0 := Real.pi_pos.le
  slope0 := by positivity
  bound := fun x ↦ by
    have P:=trace_positive hN b t x
    have J:=subset_integral_bounds (scaled s x) H
    rw [abs_of_nonneg (mul_nonneg P.le J.1)]
    calc
      _≤ Real.exp (2*|t| * size x)*Real.pi :=
        mul_le_mul (trace_bound hN b t x) J.2 J.1 (exp_pos _).le
      _=_:=by ring

def subsetWeighted {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ)
    (S : Finset (Fin N)) (H : S.Nonempty) (m : ℝ) : ℝ :=
  MassLocal.V (subsetTest hN b t s S H) s m

def subsetWeighted1 {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ)
    (S : Finset (Fin N)) (H : S.Nonempty) (m : ℝ) : ℝ :=
  MassLocal.V1 (subsetTest hN b t s S H) s m

def rawWilsonBox {N : ℕ} (b : Bool) (t s m : ℝ) : ℝ :=
  ∫ x : cartan N, traceCircle b t x*F s m x *
    (EllipsoidInstantonSectors.coefficient (scaled s x) 1 1 (shifted m) 1).re ∂weylMeasure N

/-- The true coefficient is the mass polynomial times a finite sum of
bounded subset insertions. Membership witnesses only select nonempty subsets. -/
def weightedColour {N : ℕ} (hN : 0<N) (b : Bool) (t s m : ℝ) : ℝ :=
  ∑ S ∈ (nonemptySubsets N).attach,
    subCoefficient S.val m * subsetWeighted hN b t s S.val (chosen_nonempty S.property) m

theorem signedMassIntegrable {N : ℕ} (A : MassLocal.Signed N) (s : ℝ) {m : ℝ}
    (M : |m|≤1) : Integrable (fun x ↦ A.f x*F s m x) (weylMeasure N) :=
  (dom_integrable (major A) s).mono'
    (A.meas.mul (MassHessian.insertion_meas N s m).1).aestronglyMeasurable
    (Eventually.of_forall (fun x ↦ (signed_envelope A s x (abs_le.mp M)).1))

theorem rawWilsonBox_integrable {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ)
    (S0 : s≠0) {m : ℝ} (M : |m|≤1) :
    Integrable (fun x : cartan N ↦ traceCircle b t x*F s m x *
      (EllipsoidInstantonSectors.coefficient (scaled s x) 1 1 (shifted m) 1).re) (weylMeasure N) := by
  let funU := fun (U : (nonemptySubsets N)) (x : cartan N) ↦
    subCoefficient U.val m * ((subsetTest hN b t s U.val (chosen_nonempty U.property)).f x*F s m x)
  have D (U : (nonemptySubsets N)) : Integrable (funU U) (weylMeasure N) :=
    (signedMassIntegrable (subsetTest hN b t s U.val (chosen_nonempty U.property)) s M).const_mul (subCoefficient U.val m)
  have J : Integrable (fun x ↦ ∑ U ∈ (nonemptySubsets N).attach,funU U x) (weylMeasure N) :=
    integrable_finsetSum _ (fun U _ ↦ D U)
  apply (J.const_mul (-m^2)).congr
  filter_upwards [weyl_regular (N:=N)] with x X
  rw [actual_mass_real _ (scaled_injective x s S0 X) M,regular_mass_polynomial]
  unfold regularColour funU
  simp only [subsetTest]
  rw [←Finset.sum_attach (nonemptySubsets N) (fun U ↦ subCoefficient U m*subsetIntegral (scaled s x) U)]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl;intro U _
  ring

theorem rawWilsonBox_eq {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ)
    (S0 : s≠0) {m : ℝ} (M : |m|≤1) :
    rawWilsonBox (N:=N) b t s m = -m^2*weightedColour hN b t s m := by
  unfold rawWilsonBox
  have E : (fun x : cartan N ↦ traceCircle b t x*F s m x *
      (EllipsoidInstantonSectors.coefficient (scaled s x) 1 1 (shifted m) 1).re) =ᵐ[weylMeasure N]
      (fun x ↦ -m^2*∑ U ∈ (nonemptySubsets N).attach,
      subCoefficient U.val m * ((subsetTest hN b t s U.val (chosen_nonempty U.property)).f x*F s m x)) := by
    filter_upwards [weyl_regular (N:=N)] with x X
    rw [actual_mass_real _ (scaled_injective x s S0 X) M,regular_mass_polynomial]
    unfold regularColour
    simp only [subsetTest]
    rw [←Finset.sum_attach (nonemptySubsets N) (fun U ↦ subCoefficient U m*subsetIntegral (scaled s x) U)]
    simp_rw [Finset.mul_sum]
    apply sum_congr rfl;intro U _
    ring
  rw [integral_congr_ae E,integral_const_mul,weightedColour]
  congr 1
  rw [integral_finsetSum _ (fun U _ ↦ (signedMassIntegrable (subsetTest hN b t s U.val (chosen_nonempty U.property)) s M).const_mul _)]
  apply sum_congr rfl;intro U _
  rw [integral_const_mul]
  rfl

theorem subCoeff_smooth {N : ℕ} (S : Finset (Fin N)) : ContDiff ℝ 2 (subCoefficient S) := by
  unfold subCoefficient mc
  fun_prop

def weightedColour1 {N : ℕ} (hN : 0<N) (b : Bool) (t s m : ℝ) : ℝ :=
  ∑ S ∈ (nonemptySubsets N).attach,
    (deriv (subCoefficient S.val) m * subsetWeighted hN b t s S.val (chosen_nonempty S.property) m +
    subCoefficient S.val m * subsetWeighted1 hN b t s S.val (chosen_nonempty S.property) m)

theorem weightedColour_d1 {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) {m : ℝ} (M : m∈Ioo (-1:ℝ) 1) :
    HasDerivAt (weightedColour hN b t s) (weightedColour1 hN b t s m) m := by
  unfold weightedColour weightedColour1
  apply HasDerivAt.fun_sum
  intro S _
  exact (((subCoeff_smooth S.val).differentiable (by norm_num) m).hasDerivAt.mul
    (V_derivative (subsetTest hN b t s S.val (chosen_nonempty S.property)) s M)).congr_deriv rfl

theorem weightedColour1_continuous {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) :
    ContinuousAt (weightedColour1 hN b t s) 0 := by
  have M : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have R := HasDerivAt.fun_sum (u:=(nonemptySubsets N).attach) (fun (S : (nonemptySubsets N)) _ ↦
    (((subCoeff_smooth S.val).differentiable_deriv_two 0).hasDerivAt.mul
      (V_derivative (subsetTest hN b t s S.val (chosen_nonempty S.property)) s M)).add
    (((subCoeff_smooth S.val).differentiable (by norm_num) 0).hasDerivAt.mul
      (V1_derivative_zero (subsetTest hN b t s S.val (chosen_nonempty S.property)) s)))
  exact R.continuousAt

theorem weightedColour_zero {N : ℕ} (hN : 0<N) (b : Bool) (t s : ℝ) :
    -2*weightedColour hN b t s 0 =
      ∫ x : cartan N,traceCircle b t x*regularHessian (scaled s x) ∂weylMeasure N := by
  have H (x : cartan N) : traceCircle b t x*regularHessian (scaled s x)=
    ∑ U ∈ (nonemptySubsets N).attach, (-2*subCoefficient U.val 0)*((subsetTest hN b t s U.val (chosen_nonempty U.property)).f x) := by
    rw [←regularColour_zero,regularColour,
      ←Finset.sum_attach (nonemptySubsets N) (fun U ↦ subCoefficient U 0*subsetIntegral (scaled s x) U)]
    simp only [subsetTest]
    simp_rw [Finset.mul_sum]
    apply sum_congr rfl;intro U _;ring
  simp_rw [H]
  unfold weightedColour subsetWeighted
  simp only [V_zero]
  rw [integral_finsetSum _ (fun U _ ↦ (signed_int (subsetTest hN b t s U.val (chosen_nonempty U.property))).const_mul _),Finset.mul_sum]
  apply sum_congr rfl;intro U _
  rw [integral_const_mul]
  ring

#print axioms rawWilsonBox_integrable
#print axioms rawWilsonBox_eq
#print axioms weightedColour_zero
end AdS5CFT4.Localization.OneBox
