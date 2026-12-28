import AdS5CFT4.Localization.SphereBridgeMatrixDictionary
import Mathlib.Analysis.Matrix.Normed
/-! # Original trace of the actual matrix exponential
The operator norm is submultiplicative and the trace is a bounded
finite-dimensional linear map. Thus its genuine entire series is
exactly the original trace powers, not a separate generating symbol.
-/
noncomputable section
open MeasureTheory Finset Complex MvPolynomial
open scoped Matrix.Norms.Operator
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
def traceCL{N:ℕ}:MatN N→L[ℂ]ℂ:=
    (Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap
theorem trace_norm{N:ℕ}(M:MatN N):‖Matrix.trace M‖≤(N:ℝ)*‖M‖:=by
  unfold Matrix.trace
  calc _≤∑i:Fin N,‖M i i‖:=norm_sum_le _ _
    _≤_:=by simpa using (sum_le_sum (s:=univ) (fun i _↦Matrix.norm_apply_le_linfty_opNorm M i i))
def traceTerm{N:ℕ}(p:ℕ)(M:MatN N):ℂ:=
    (p.factorial:ℂ)⁻¹*Matrix.trace (M^p)
def matrixWilson{N:ℕ}(M:MatN N):ℂ:=Matrix.trace (NormedSpace.exp M)
theorem trace_term_norm{N:ℕ}[NeZero N](p:ℕ)(M:MatN N):
    ‖traceTerm p M‖≤(N:ℝ)*(‖M‖^p/(p.factorial:ℝ)):=by
  unfold traceTerm
  rw [norm_mul,norm_inv,norm_natCast]
  calc _≤(p.factorial:ℝ)⁻¹*((N:ℝ)*‖M^p‖):=
    mul_le_mul_of_nonneg_left (trace_norm _) (by positivity)
    _≤(p.factorial:ℝ)⁻¹*((N:ℝ)*‖M‖^p):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_pow_le M p) (by positivity)) (by positivity)
    _=_:=by ring
theorem trace_term_hasSum{N:ℕ}(M:MatN N):HasSum (fun p:ℕ↦traceTerm p M) (matrixWilson M):=by
  have H:=traceCL.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) M)
  change HasSum (fun p:ℕ↦Matrix.trace ((p.factorial:ℂ)⁻¹ • M^p)) (Matrix.trace (NormedSpace.exp M)) at H
  simpa only [Matrix.trace_smul,smul_eq_mul,traceTerm,matrixWilson] using H
theorem trace_term_abs_sum{N:ℕ}[NeZero N](M:MatN N):Summable (fun p:ℕ↦‖traceTerm p M‖):=
  ((Real.summable_pow_div_factorial ‖M‖).mul_left (N:ℝ)).of_nonneg_of_le (fun _↦norm_nonneg _) (fun p↦trace_term_norm p M)
theorem trace_abs_total{N:ℕ}[NeZero N](M:MatN N):
    (∑'p,‖traceTerm p M‖)≤(N:ℝ)*Real.exp ‖M‖:=by
  have H:HasSum (fun p:ℕ↦‖M‖^p/(p.factorial:ℝ)) (Real.exp ‖M‖):=by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  rw [←H.tsum_eq,←tsum_mul_left]
  exact (trace_term_abs_sum M).tsum_le_tsum (fun p↦trace_term_norm p M) (H.summable.mul_left _)
def formalMatrix(N:ℕ):Matrix (Fin N) (Fin N) (MvPolynomial (Edge N) ℂ):=fun i j↦X (i,j)
def rawTraceTerm(N:ℕ)(t:ℝ)(p:ℕ):MvPolynomial (Edge N) ℂ:=
    C ((p.factorial:ℂ)⁻¹)*Matrix.trace ((C (σ:=Edge N) (t:ℂ)•formalMatrix N)^p)
theorem true_poly_term{N:ℕ}(t:ℝ)(p:ℕ)(M:MatN N):
    rawMatrix (rawTraceTerm N t p) M=traceTerm p ((t:ℂ)•M):=by
  unfold rawTraceTerm rawMatrix traceTerm
  rw [map_mul,eval_C]
  congr 1
  change (Matrix.trace ((C (σ:=Edge N) (t:ℂ)•formalMatrix N)^p)).eval _ = _
  rw [AddMonoidHom.map_trace,Matrix.map_pow]
  congr 2
  ext i j
  simp [formalMatrix,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
#print axioms trace_term_hasSum
#print axioms trace_abs_total
#print axioms true_poly_term
end AdS5CFT4.Localization.SphereBridge
