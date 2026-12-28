import AdS5CFT4.Localization.MassWeakFiniteRank
/-! # Zero Taylor-series radius for the original fixed-rank Gaussian response
Every physical rank N≥2 has a nonnegative gap polynomial of
strictly positive total mass, hence its real zero set is finite.
The underlying true Gaussian has positive measure on arbitrarily
distant nonempty intervals. This proves term-test failure for
every nonzero coupling, without fitting factorial growth.
-/
noncomputable section
open Real Finset Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped Topology NNReal
namespace AdS5CFT4.Localization.MassWeakSeries
open MassKernel MassLaplacianKernel JointHermite

theorem gapPolynomial_nonzero(n:ℕ):gapPolynomial (n+2)≠0:=by
  intro E
  have H:=JointHermite.gap_mass n
  unfold JointHermite.gapMoment gapWeight at H
  rw [E] at H
  simp only [Polynomial.eval_zero, mul_zero,integral_zero] at H
  have P:0 < (n+2:ℝ)*(n+1):=by positivity
  linarith

theorem gapWeight_ae_positive(n:ℕ):
    ∀ᵐ z:ℝ ∂gaussianReal 0 2,0 < gapWeight n z:=by
  have H:((gaussianReal 0 2) {z:ℝ|Polynomial.IsRoot (gapPolynomial (n+2)) z})=0:=
    (gaussianReal_absolutelyContinuous (0:ℝ) (by norm_num : (2:ℝ≥0)≠0))
      ((Polynomial.finite_setOfPred_isRoot (gapPolynomial_nonzero n)).measure_zero volume)
  have E:∀ᵐ z:ℝ ∂gaussianReal 0 2,¬Polynomial.IsRoot (gapPolynomial (n+2)) z:=
    (ae_iff).2 (by simpa only [not_not] using H)
  filter_upwards [E] with z Z
  exact lt_of_le_of_ne (gap_weight_form_nonnegative n z) (Ne.symm Z)

theorem gaussian_interval_pos(R:ℝ):0 < (gaussianReal 0 2) (Ioo R (R+1)):=by
  apply pos_iff_ne_zero.mpr
  intro E
  have H:=gaussianReal_absolutelyContinuous' (0:ℝ) (by norm_num : (2:ℝ≥0)≠0) E
  rw [Real.volume_Ioo] at H
  simp at H

def tailWeight(n:ℕ)(R:ℝ):ℝ:=∫z in Ioo R (R+1),gapWeight n z ∂gaussianReal 0 2
theorem tail_positive(n:ℕ)(R:ℝ):0 < tailWeight n R:=by
  let μ:Measure ℝ:=(gaussianReal 0 2).restrict (Ioo R (R+1))
  have H:Integrable (gapWeight n) μ:=by
    apply (gaussian_poly_int (gapPolynomial (n+2))).integrableOn
  have E:0 ≤ᵐ[μ] gapWeight n:=Filter.Eventually.of_forall (gap_weight_form_nonnegative n)
  apply (integral_pos_iff_support_of_nonneg_ae E H).2
  have P:∀ᵐz:ℝ ∂μ,0 < gapWeight n z:=
    (gapWeight_ae_positive n).filter_mono (ae_mono Measure.restrict_le_self)
  have S:Function.support (gapWeight n)=ᵐ[μ] univ:=by
    filter_upwards [P] with z Z
    simp [Function.support,Z.ne']
  rw [measure_congr S]
  change 0 < ((gaussianReal 0 2).restrict (Ioo R (R+1))) univ
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact gaussian_interval_pos R

theorem weighted_moment_lower(n k:ℕ)(s R:ℝ)(R0:0 < R)(U:1 ≤ |s| *R):
    tailWeight n R≤|s|^(2*(k+1))*JointHermite.gapMoment n (2*(k+1)):=by
  let f:=fun z:ℝ↦|s|^(2*(k+1))*(z^(2*(k+1))*gapWeight n z)
  have I:Integrable f (gaussianReal 0 2):=(moment_int n _).const_mul _
  have N(z:ℝ):0 ≤ f z:=by
    unfold f
    rw [show 2*(k+1)=(k+1)*2 by omega,pow_mul z]
    have :=gap_weight_form_nonnegative n z
    positivity
  unfold tailWeight JointHermite.gapMoment
  rw [←integral_const_mul]
  calc
    _≤∫z in Ioo R (R+1),f z ∂gaussianReal 0 2:=by
      apply integral_mono_ae (gaussian_poly_int (gapPolynomial (n+2))).integrableOn I.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z Z
      have Z0:0≤z:=R0.le.trans Z.1.le
      have H:1 ≤ |s| *z:=U.trans (mul_le_mul_of_nonneg_left Z.1.le (abs_nonneg _))
      have F:1≤(|s| *z)^(2*(k+1)):=one_le_pow₀ H
      change gapWeight n z ≤ |s|^(2*(k+1))*(z^(2*(k+1))*gapWeight n z)
      rw [←mul_assoc,←mul_pow]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right F (gap_weight_form_nonnegative n z)
    _≤∫z:ℝ,f z ∂gaussianReal 0 2:=by
      exact setIntegral_le_integral I (Eventually.of_forall N)
    _=_:=rfl

theorem finite_term_abs(n k:ℕ)(s:ℝ):
    |finiteCoeff n k s|=A k*MassKernel.moment (2*k+3)*
      (|s|^(2*(k+1))*JointHermite.gapMoment n (2*(k+1))):=by
  unfold finiteCoeff
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (A_nonneg k),
    abs_of_nonneg (moment_nonneg _),abs_of_nonneg (moment_even_nonneg n (k+1))]
  ring

theorem fixed_rank_divergent(n:ℕ){s:ℝ}(S:s≠0):
    ¬Summable (fun k↦finiteCoeff n k s):=by
  let R:=1/|s|
  have R0:0 < R:=by unfold R;exact one_div_pos.mpr (abs_pos.mpr S)
  have U:1 ≤ |s| *R:=by unfold R;field_simp [abs_ne_zero.mpr S] <;>norm_num
  have P:=tail_positive n R
  have L(k:ℕ):tailWeight n R≤|finiteCoeff n k s|:=by
    rw [finite_term_abs]
    have M:=weighted_moment_lower n k s R R0 U
    have F:0≤|s|^(2*(k+1))*JointHermite.gapMoment n (2*(k+1)):=
      mul_nonneg (pow_nonneg (abs_nonneg _) _) (moment_even_nonneg n _)
    calc
      _≤_:=M
      _=1*(|s|^(2*(k+1))*JointHermite.gapMoment n (2*(k+1))):=by ring
      _≤_:=mul_le_mul_of_nonneg_right
        (one_le_mul_of_one_le_of_one_le (A_lower k) (moment_lower k)) F
  intro H
  have T:=H.tendsto_atTop_zero.abs
  obtain ⟨k,Hk⟩:=eventually_atTop.1 (T.eventually (Iio_mem_nhds P))
  have B:=Hk k le_rfl
  have E:=L k
  linarith
#print axioms gapWeight_ae_positive
#print axioms tail_positive
#print axioms fixed_rank_divergent
end AdS5CFT4.Localization.MassWeakSeries
