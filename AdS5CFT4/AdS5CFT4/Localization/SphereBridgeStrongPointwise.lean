import AdS5CFT4.Localization.SphereBridgeStrongSource
import AdS5CFT4.Localization.SphereBridgeWilsonSpectral
/-! # Actual pointwise upper and lower on the two Hermitian Wilson traces
The upper uses the true finite-N eigenvector projectors and the
optimally bounded Gaussian dual coefficient. The lower uses
explicit diagonal colour projectors attaining that bound. Both
traces are the same convergent matrix exponentials as before.
-/
noncomputable section
open MeasureTheory Finset Real
open scoped Matrix Matrix.Norms.Operator
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
def wilsonPairReal{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m):ℝ:=
    (matrixWilson (sourceMatrix g t d i z)).re*(matrixWilson (sourceMatrix g s d k z)).re
theorem wilson_re_bound{N:ℕ}[NeZero N](M:MatN N):
    |(matrixWilson M).re|≤(N:ℝ)*Real.exp ‖M‖:=by
  calc _≤‖matrixWilson M‖:=Complex.abs_re_le_norm _
    _≤(N:ℝ)*Real.exp ‖M‖:=by
      rw [←(trace_term_hasSum M).tsum_eq]
      exact (norm_tsum_le_tsum_norm (trace_term_abs_sum M)).trans (trace_abs_total M)
@[fun_prop] theorem matrix_wilson_cont{N:ℕ}:Continuous (matrixWilson (N:=N)):=by
  exact traceCL.continuous.comp NormedSpace.exp_continuous
theorem wilson_pair_i{N m:ℕ}[NeZero N](g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ):
    Integrable (wilsonPairReal (N:=N) g t s d i k) (colourMeasure N m):=by
  have H:Continuous (wilsonPairReal (N:=N) g t s d i k):=by
    unfold wilsonPairReal
    fun_prop
  apply Integrable.mono' ((increment_exp_i (N:=N) (amplitude (N:=N) g t d i+amplitude (N:=N) g s d k)).const_mul ((N:ℝ)^2)) H.aestronglyMeasurable
  filter_upwards with z
  unfold wilsonPairReal
  simp only [norm_mul,Real.norm_eq_abs]
  have J:=mul_le_mul (wilson_re_bound (sourceMatrix g t d i z)) (wilson_re_bound (sourceMatrix g s d k z))
    (abs_nonneg _) (by positivity)
  refine J.trans ?_
  rw [show (N:ℝ)*Real.exp ‖sourceMatrix g t d i z‖*((N:ℝ)*Real.exp ‖sourceMatrix g s d k z‖)=
    (N:ℝ)^2*Real.exp (‖sourceMatrix g t d i z‖+‖sourceMatrix g s d k z‖) by rw [Real.exp_add];ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (matrix_pair_norm_bound g t s d i k z)) (by positivity)
theorem wilson_pair_pos{N m:ℕ}[NeZero N](g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m):
    0<wilsonPairReal g t s d i k z:=
  mul_pos (wilson_re_pos _ (source_hermitian g t d i z)) (wilson_re_pos _ (source_hermitian g s d k z))
theorem wilson_pair_upper{N m:ℕ}[NeZero N](g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m):
    wilsonPairReal g t s d i k z≤(N:ℝ)^2*Real.exp (Real.sqrt (optV (actualCoeff g t d i) (actualCoeff g s d k))*Real.sqrt (colourSq z)):=by
  let H:=source_hermitian g t d i z
  let K:=source_hermitian g s d k z
  have E(a b:Fin N):H.eigenvalues a+K.eigenvalues b≤
      Real.sqrt (optV (actualCoeff g t d i) (actualCoeff g s d k))*Real.sqrt (colourSq z):=by
    rw [eigen_source_read g t d i z H a,eigen_source_read g s d k z K b,dual_pair_read]
    refine (colour_cauchy _ z).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    exact projector_dual_upper _ _ _ _ (H.eigenvectorBasis.orthonormal.1 a) (K.eigenvectorBasis.orthonormal.1 b)
  unfold wilsonPairReal
  rw [matrix_exp_eigensum _ H,matrix_exp_eigensum _ K,Complex.re_sum,Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum,←Real.exp_add]
  calc _≤∑a:Fin N,∑b:Fin N,Real.exp (Real.sqrt (optV (actualCoeff g t d i) (actualCoeff g s d k))*Real.sqrt (colourSq z)):=
      sum_le_sum (fun a _↦sum_le_sum (fun b _↦Real.exp_le_exp.mpr (E a b)))
    _=_:=by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,pow_two,mul_assoc]
theorem wilson_pair_lower{N m:ℕ}[NeZero N](g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m)(a b:Fin N):
    Real.exp (colourDot (dualColour (actualCoeff g t d i) (actualCoeff g s d k)
      (diagCoord a) (diagCoord b)) z)≤wilsonPairReal g t s d i k z:=by
  unfold wilsonPairReal
  rw [←dual_pair_read,←diagonal_read g t d i z a,←diagonal_read g s d k z b,Real.exp_add]
  exact mul_le_mul (diagonal_below_trace_exp (source_hermitian g t d i z) a)
    (diagonal_below_trace_exp (source_hermitian g s d k z) b)
    (Real.exp_nonneg _) (wilson_re_pos _ (source_hermitian g t d i z)).le
theorem dual_colour_scale{N m:ℕ}(a b:Fin m→ℝ)(u v:Edge N→ℝ)(T:ℝ):
    dualColour (T • a) (T • b) u v=T•dualColour a b u v:=by
  funext e j
  simp [dualColour,smul_eq_mul];ring
theorem colour_dot_scale{N m:ℕ}(h z:ColourState N m)(T:ℝ):colourDot (T•h) z=T*colourDot h z:=by
  unfold colourDot
  simp_rw [Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
theorem actual_coef_scale{m:ℕ}(g t T:ℝ)(d:Fin m→ℝ)(i:ℕ):
    actualCoeff g (T*t) d i=T•actualCoeff g t d i:=by
  funext j
  simp [actualCoeff,smul_eq_mul];ring
theorem optV_scale{m:ℕ}(a b:Fin m→ℝ)(T:ℝ):optV (T•a) (T•b)=T^2*optV a b:=by
  unfold optV coefSq coefCross
  simp_rw [Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum]
  have E:(∑j:Fin m,T*a j*(T*b j))=T^2*∑j,a j*b j:=by
    rw [mul_sum];apply sum_congr rfl;intro j _;ring
  rw [E]
  have J:T^2*max (∑j,a j*b j) 0=max (T^2*(∑j,a j*b j)) 0:=by rw [mul_max_of_nonneg _ _ (sq_nonneg T),mul_zero]
  rw [←J];ring
theorem wilson_scaled_lower{N m:ℕ}[NeZero N](g t s T:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m)(a b:Fin N):
    Real.exp (T*colourDot (dualColour (actualCoeff g t d i) (actualCoeff g s d k)
      (diagCoord a) (diagCoord b)) z)≤wilsonPairReal g (T*t) (T*s) d i k z:=by
  simpa only [actual_coef_scale,dual_colour_scale,colour_dot_scale] using wilson_pair_lower g (T*t) (T*s) d i k z a b
theorem wilson_scaled_upper{N m:ℕ}[NeZero N](g t s:ℝ){T:ℝ}(P:0≤T)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m):
    wilsonPairReal g (T*t) (T*s) d i k z≤(N:ℝ)^2*
      Real.exp (T*Real.sqrt (optV (actualCoeff g t d i) (actualCoeff g s d k))*Real.sqrt (colourSq z)):=by
  have H:=wilson_pair_upper g (T*t) (T*s) d i k z
  rwa [actual_coef_scale,actual_coef_scale,optV_scale,Real.sqrt_mul (sq_nonneg T),Real.sqrt_sq P] at H
#print axioms wilson_pair_upper
#print axioms wilson_pair_lower
#print axioms wilson_scaled_upper
end AdS5CFT4.Localization.SphereBridge
