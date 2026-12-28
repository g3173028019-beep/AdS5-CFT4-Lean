import AdS5CFT4.Localization.MassWilsonFourthExact
import AdS5CFT4.Localization.MassWilsonWeak
import AdS5CFT4.SUSY.FourthMassBands
/-! Fixed positive exponentially bounded Wilson/test insertion.
Actual divided weak mass^4 cumulant is its centered quadratic
gap covariance with coefficient -120 ζ(5). The true Taylor
remainder is integrable over the WHOLE Weyl domain. -/
noncomputable section
open MeasureTheory Real Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson
open MassLinear MassKernel MassAction MassPairs MassHessian
open AdS5CFT4.SUSY.SphereFourth

theorem pair_four_nonneg{N:ℕ}(x:cartan N):0≤pair 4 x:=by unfold pair;positivity
theorem pair_four_bound{N:ℕ}(x:cartan N):pair 4 x≤(N:ℝ)^2*exp (8*size x):=by
  unfold pair
  calc
    _≤∑i:Fin N,∑j:Fin N,exp (8*size x):=by
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro j _
      have A:|x i-x j|≤2*size x:=(abs_sub _ _).trans (by linarith [coord_le x i,coord_le x j])
      have B:2*size x≤exp (2*size x):=by linarith [add_one_le_exp (2*size x)]
      have H:=pow_le_pow_left₀ (abs_nonneg (x i-x j)) (A.trans B) 4
      rw [←abs_pow,abs_of_nonneg (by positivity:(0:ℝ)≤(x i-x j)^4),←exp_natCast_mul] at H
      convert H using 1
      congr 1;ring
    _=_:=by simp;ring

theorem test_cap_pos{N:ℕ}(W:Test N):0<W.cap:=by
  have H:0<W.cap*exp (W.slope*size (0:cartan N)):=(W.positive _).trans_le (W.bound _)
  exact pos_of_mul_pos_left H (exp_pos _).le

theorem pair_four_integrable{N:ℕ}(W:Test N):
    Integrable (fun x↦W.w x*pair 4 x) (weylMeasure N):=by
  apply ((size_exp N (W.slope+8)).const_mul (W.cap*(N:ℝ)^2)).mono'
  · exact (W.measurable.mul (by unfold pair;fun_prop)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (W.positive x).le (pair_four_nonneg x))]
    calc
      _≤(W.cap*exp (W.slope*size x))*((N:ℝ)^2*exp (8*size x)):=
        mul_le_mul (W.bound x) (pair_four_bound x) (pair_four_nonneg x) (by positivity [test_cap_pos W])
      _=_:=by rw [add_mul,exp_add];ring

theorem weighted_full_int{N:ℕ}(W:Test N)(s:ℝ):
    Integrable (fun x↦W.w x*(3*(insert s x)^2+L4 s x 0)) (weylMeasure N):=by
  have T:Integrable (fun x↦W.w x*F4 s 0 x) (weylMeasure N):=
    (fourthDom_int W s).mono' (W.measurable.mul (meas_F4 N s 0)).aestronglyMeasurable
      (Eventually.of_forall (fun x↦(fourth_envelope W s x (by constructor <;> norm_num:0∈Icc (-1:ℝ) 1)).2))
  simpa [F4,F] using T

theorem denominator_pos{N:ℕ}(W:Test N):0<∫x,W.w x ∂weylMeasure N:=by
  simpa only [weightedZ_zero] using weightedZ_positive0 W 0

theorem fourth_band_measured{N:ℕ}(W:Test N)(s:ℝ):
    contact N-E₂ s*avg W (pair 2)≤avg W (fun x↦3*(insert s x)^2+L4 s x 0) ∧
    avg W (fun x↦3*(insert s x)^2+L4 s x 0)≤contact N-E₂ s*avg W (pair 2)+E₄ N s*avg W (pair 4):=by
  have I:Integrable (fun x↦W.w x*contact N) (weylMeasure N):=(observable_int W).mul_const _
  have J:Integrable (fun x↦E₂ s*(W.w x*pair 2 x)) (weylMeasure N):=(weighted_pair_integrable W).const_mul _
  have K:Integrable (fun x↦E₄ N s*(W.w x*pair 4 x)) (weylMeasure N):=(pair_four_integrable W).const_mul _
  have F:=weighted_full_int W s
  have L:=integral_mono (I.sub J) F (fun x↦by
    have H:=mul_le_mul_of_nonneg_left (full_band s x).1 (W.positive x).le
    dsimp only [Pi.sub_apply]
    linear_combination H)
  have U:=integral_mono F ((I.sub J).add K) (fun x↦by
    have H:=mul_le_mul_of_nonneg_left (full_band s x).2 (W.positive x).le
    dsimp only [Pi.sub_apply,Pi.add_apply]
    linear_combination H)
  rw [integral_sub' I J,integral_mul_const,integral_const_mul] at L
  rw [integral_add' (I.sub J) K,integral_sub' I J,integral_mul_const,integral_const_mul,integral_const_mul] at U
  unfold avg
  have P:=denominator_pos W
  constructor
  · apply (le_div_iff₀ P).mpr
    field_simp [P.ne']
    linarith only [L]
  · apply (div_le_iff₀ P).mpr
    field_simp [P.ne']
    linarith only [U]

theorem averaged_fourth_limit{N:ℕ}(W:Test N):
    Tendsto (fun s:ℝ↦(avg W (fun x↦3*(insert s x)^2+L4 s x 0)-contact N)/s^2)
      (𝓝[≠] 0) (𝓝 (-120*moment 5*avg W (pair 2))):=by
  let k:= -120*moment 5*avg W (pair 2)
  let c:=(420*moment 7+3*(6*moment 3)^2*(N:ℝ)^2)*avg W (pair 4)
  have T:Tendsto (fun s:ℝ↦k+c*s^2) (𝓝[≠] 0) (𝓝 k):=by
    have H:Continuous (fun s:ℝ↦k+c*s^2):=by fun_prop
    simpa using (H.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
  · filter_upwards [self_mem_nhdsWithin] with s S
    have H:= (fourth_band_measured W s).1
    apply (le_div_iff₀ (sq_pos_of_ne_zero S)).mpr
    unfold k E₂ at *
    linarith only [H]
  · filter_upwards [self_mem_nhdsWithin] with s S
    have H:= (fourth_band_measured W s).2
    apply (div_le_iff₀ (sq_pos_of_ne_zero S)).mpr
    unfold k c E₂ E₄ at *
    linarith only [H]

theorem disconnected_vanish{N:ℕ}(W:Test N):
    Tendsto (fun s:ℝ↦(avg W (insert s))^2/s^2) (𝓝[≠] 0) (𝓝 0):=by
  have H:=((actual_weighted_limit W).div_const (∫x,W.w x ∂weylMeasure N))
  have T: Tendsto (fun s:ℝ↦s) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have U:=(H.mul T).pow 2
  simp only [mul_zero,zero_pow (by decide:2≠0)] at U
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  unfold avg
  field_simp [S]
theorem own_fourth_weak{N:ℕ}(W:Test N):
    Tendsto (fun s:ℝ↦(ownFourth W s-contact N)/s^2)
      (𝓝[≠] 0) (𝓝 (-120*moment 5*avg W (pair 2))):=by
  have T:=(averaged_fourth_limit W).sub ((disconnected_vanish W).const_mul 3)
  simp only [mul_zero,sub_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  rw [own_fourth]
  ring

theorem weak_mixed_fourth{N:ℕ}(W:Test N):
    Tendsto (fun s:ℝ↦mixedFourth W s/s^2)
      (𝓝[≠] 0) (𝓝 (-120*moment 5*(avg W (pair 2)-avg (unitTest N) (pair 2)))):=by
  have H:=(own_fourth_weak W).sub (own_fourth_weak (unitTest N))
  have E:-120*moment 5*avg W (pair 2)-(-120*moment 5*avg (unitTest N) (pair 2))=
      -120*moment 5*(avg W (pair 2)-avg (unitTest N) (pair 2)):=by ring
  rw [E] at H
  apply H.congr'
  filter_upwards with s
  rw [mixed_fourth]
  ring
#print axioms weak_mixed_fourth
end AdS5CFT4.Localization.MassWilson
