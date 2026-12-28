import AdS5CFT4.Localization.InverseGapEnergy
import AdS5CFT4.Localization.GapBorelEvenPoly
/-! # The inverse-square test of the actual Hermite gap marginal
The collision zero and even finite polynomial make the unbounded
inverse-gap observable integrable after the correct Gaussian weight.
Bounded truncations are admitted by the already proved measured
Hermite two-eigenvalue formula; actual dominated limits then give
the singular test without assuming the bounded theorem already
covered inverse powers.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Filter Polynomial
open scoped NNReal Topology
namespace AdS5CFT4.Localization.InverseGap
open JointHermite

def invSq(z:ℝ):ℝ:=(z⁻¹)^2
def dividedGap(n:ℕ)(z:ℝ):ℝ:=
    ∑h∈range ((gapPolynomial (n+2)).natDegree+1),(gapPolynomial (n+2)).coeff (2*h)*z^(2*h-2)

theorem coeff0(n:ℕ):(gapPolynomial (n+2)).coeff 0=0:=by
  rw [Polynomial.coeff_zero_eq_eval_zero,gap_polynomial_zero]

theorem divided_exact(n:ℕ){z:ℝ}(Z:z≠0):invSq z*gapWeight n z=dividedGap n z:=by
  rw [GapBorel.actual_even]
  unfold dividedGap
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  by_cases H:h=0
  · subst h;simp [coeff0]
  · rw [show 2*h=2*h-2+2 by omega,pow_add]
    -- only the coefficient's numeric index should remain 2h
    have E:2*h-2+2=2*h:=by omega
    simp only [E]
    unfold invSq
    field_simp [Z] <;>ring

theorem gaussian_nonzero:∀ᵐz:ℝ ∂gaussianReal 0 2,z≠0:=by
  apply ae_iff.2
  apply gaussianReal_absolutelyContinuous (0:ℝ) (by norm_num:(2:ℝ≥0)≠0)
  simp

theorem divided_integrable(n:ℕ):Integrable (fun z:ℝ↦invSq z*gapWeight n z) (gaussianReal 0 2):=by
  have I:Integrable (dividedGap n) (gaussianReal 0 2):=integrable_finsetSum _ (fun h _↦
    (DGWThreeGap.power_integrable 2 (2*h-2)).const_mul _)
  exact I.congr (gaussian_nonzero.mono (fun z H↦(divided_exact n H).symm))

def trunc(k:ℕ)(z:ℝ):ℝ:=min (k:ℝ) (invSq z)

theorem trunc_nonneg(k:ℕ)(z:ℝ):0 ≤ trunc k z:=le_min (by positivity) (sq_nonneg _)
theorem trunc_le(k:ℕ)(z:ℝ):trunc k z ≤ invSq z:=min_le_right _ _
theorem trunc_measurable(k:ℕ):Measurable (trunc k):=by unfold trunc invSq;fun_prop
theorem trunc_limit(z:ℝ):Tendsto (fun k:ℕ↦trunc k z) atTop (𝓝 (invSq z)):=by
  obtain ⟨K,L⟩:=exists_nat_ge (invSq z)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop K] with k H
  exact (min_eq_right (L.trans (by exact_mod_cast H))).symm

def weightedTrunc(N k:ℕ)(x:cartan N):ℝ:=
    weylWeight x*∑i:Fin N,∑j:Fin N,trunc k (x i-x j)

theorem weightedTrunc_measurable(N k:ℕ):Measurable (weightedTrunc N k):=by
  unfold weightedTrunc
  have W:Measurable (weylWeight:cartan N→ℝ):=by
    rw [show (weylWeight:cartan N→ℝ)=(fun x↦(∏i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2) from funext weylWeight_differences]
    fun_prop
  exact W.mul (Finset.measurable_sum _ (fun i _↦Finset.measurable_sum _ (fun j _↦
    (trunc_measurable k).comp (by fun_prop))))

theorem weightedTrunc_bound(N k:ℕ)(x:cartan N):
    ‖weightedTrunc N k x‖ ≤ weylWeight x*∑i:Fin N,h x i:=by
  unfold weightedTrunc
  have W0:0 ≤ weylWeight x:=sq_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg W0 (sum_nonneg (fun i _↦sum_nonneg (fun j _↦trunc_nonneg k _))))]
  apply mul_le_mul_of_nonneg_left _ W0
  unfold h r
  exact sum_le_sum (fun i _↦sum_le_sum (fun j _↦trunc_le k _))

theorem weightedTrunc_point(N:ℕ)(x:cartan N):
    Tendsto (fun k:ℕ↦weightedTrunc N k x) atTop (𝓝 (weylWeight x*∑i:Fin N,h x i)):=by
  apply Tendsto.const_mul
  unfold h r
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact trunc_limit _

theorem true_trunc_limit(N:ℕ):
    Tendsto (fun k:ℕ↦∫x:cartan N,weightedTrunc N k x ∂gaussianCartan N) atTop
      (𝓝 (∫x:cartan N,weylWeight x*∑i:Fin N,h x i ∂gaussianCartan N)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun x:cartan N↦weylWeight x*∑i:Fin N,h x i)
  · exact Filter.Eventually.of_forall (fun k↦(weightedTrunc_measurable N k).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun k↦Filter.Eventually.of_forall (weightedTrunc_bound N k))
  · exact weighted_inverse_integrable N
  · exact Filter.Eventually.of_forall (weightedTrunc_point N)

theorem marginal_trunc_limit(n:ℕ):
    Tendsto (fun k:ℕ↦∫z:ℝ,trunc k z*gapWeight n z ∂gaussianReal 0 2) atTop
      (𝓝 (∫z:ℝ,invSq z*gapWeight n z ∂gaussianReal 0 2)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun z:ℝ↦invSq z*gapWeight n z)
  · exact Filter.Eventually.of_forall (fun k↦((trunc_measurable k).mul
      (gapPolynomial (n+2)).continuous.measurable).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun k↦Filter.Eventually.of_forall (fun z↦by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (trunc_nonneg k z) (gap_weight_form_nonnegative n z))]
      exact mul_le_mul_of_nonneg_right (trunc_le k z) (gap_weight_form_nonnegative n z)))
  · exact divided_integrable n
  · exact Filter.Eventually.of_forall (fun z↦(trunc_limit z).mul_const (gapWeight n z))

theorem measured_trunc(n k:ℕ):
    (∫x:cartan (n+2),weightedTrunc (n+2) k x ∂gaussianCartan (n+2))/partition (n+2)=
      ∫z:ℝ,trunc k z*gapWeight n z ∂gaussianReal 0 2:=by
  have H:=measured_gap n (trunc k) (trunc_measurable k) (Nat.cast_nonneg k)
    (fun z↦by
      rw [abs_of_nonneg (trunc_nonneg k z)]
      exact (min_le_left _ _).trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg z)]))
  change _=(∫z:ℝ,trunc k z*(gapPolynomial (n+2)).eval z ∂gaussianReal 0 2)
  rw [←H]
  unfold observed
  rw [integral_weylMeasure]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold weightedTrunc
  rw [ordered_observation n (fun p↦trunc k (p.1-p.2)) x]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases E:i=j
  · subst j;simp [trunc,invSq]
  · simp [E]

theorem true_gap_inverse(n:ℕ):
    (∫z:ℝ,invSq z*gapWeight n z ∂gaussianReal 0 2)=(n+2:ℝ)*(n+1)/2:=by
  have A:=(true_trunc_limit (n+2)).div_const (partition (n+2))
  rw [inverse_expectation] at A
  have E:(partition (n+2)*(((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)/2))/partition (n+2)=
     (n+2:ℝ)*(n+1)/2:=by
    push_cast
    field_simp [(partition_pos (n+2)).ne'] <;>ring
  rw [E] at A
  have B:=marginal_trunc_limit n
  simp_rw [measured_trunc] at A
  exact tendsto_nhds_unique B A
#print axioms true_gap_inverse
end AdS5CFT4.Localization.InverseGap
