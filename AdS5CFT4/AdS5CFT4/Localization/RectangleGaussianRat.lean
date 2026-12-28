import AdS5CFT4.Localization.RectangleBorelDensity
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
/-! Polynomial-over-positive-quadratic densities have genuine
Gaussian integrability and vanish at both infinite endpoints.
These generic estimates avoid recreating the historical long
one-instanton closure. -/
noncomputable section
open Real Polynomial MeasureTheory Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
def rat(P:Polynomial ℝ)(d:ℕ)(u:ℝ):ℝ:=P.eval u/(den u)^d

theorem epoly_int(P:Polynomial ℝ){x:ℝ}(X0:0 < x):
    Integrable (fun u:ℝ↦e x u*P.eval u):=by
  have I(k:ℕ):Integrable (fun u:ℝ↦(P.coeff k)*(u^k*e x u)):=by
    have H:=integrable_rpow_mul_exp_neg_mul_sq X0 (s:=(k:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) k] : -1 <(k:ℝ))
    exact (show Integrable (fun u:ℝ↦u^k*e x u) by simpa [Real.rpow_natCast,e] using H).const_mul _
  have H:=integrable_finsetSum (range (P.natDegree+1)) (fun i _↦I i)
  apply H.congr
  filter_upwards with u
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree<P.natDegree+1 by omega),mul_sum]
  apply sum_congr rfl
  intro i _;ring
theorem erat_int(P:Polynomial ℝ)(d:ℕ){x:ℝ}(X0:0 < x):
    Integrable (fun u:ℝ↦e x u*rat P d u):=by
  apply (epoly_int P X0).norm.mono' (by apply Measurable.aestronglyMeasurable;unfold rat den e;fun_prop)
  filter_upwards with u
  simp only [Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold rat den
  rw [abs_div,abs_of_pos (by positivity :0 < (1+u^2)^d)]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith [sq_nonneg u]))

theorem epoly_decay(P:Polynomial ℝ){x:ℝ}(X0:0 < x):
    Tendsto (fun u:ℝ↦e x u*P.eval u) (cocompact ℝ) (𝓝 0):=by
  let f:=fun u:ℝ↦∑k∈range (P.natDegree+1),|P.coeff k| *(|u|^k*e x u)
  have F(k:ℕ):Tendsto (fun u:ℝ↦|P.coeff k| *(|u|^k*e x u)) (cocompact ℝ) (𝓝 0):=by
    have H:=tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact X0 (k:ℝ)
    simpa [Real.rpow_natCast,e] using H.const_mul |P.coeff k|
  have H:Tendsto f (cocompact ℝ) (𝓝 0):=by
    unfold f
    convert tendsto_finsetSum (range (P.natDegree+1)) (fun i _↦F i) using 1
    simp
  apply squeeze_zero_norm _ H
  intro u
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<e x u from exp_pos _),Polynomial.eval_eq_sum_range' (show P.natDegree<P.natDegree+1 by omega)]
  calc
    _≤e x u*(∑i∈range (P.natDegree+1),|P.coeff i*u^i|):=by
      apply mul_le_mul_of_nonneg_left _ (show 0≤e x u from (exp_pos _).le)
      simpa only [Real.norm_eq_abs] using norm_sum_le (range (P.natDegree+1)) (fun i↦P.coeff i*u^i)
    _=_:=by unfold f;rw [mul_sum];apply sum_congr rfl;intro i _;rw [abs_mul,abs_pow];ring

theorem erat_decay(P:Polynomial ℝ)(d:ℕ){x:ℝ}(X0:0 < x):
    Tendsto (fun u:ℝ↦e x u*rat P d u) (cocompact ℝ) (𝓝 0):=by
  apply squeeze_zero_norm _ ((epoly_decay P X0).norm)
  intro u
  simp only [Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold rat den
  rw [abs_div,abs_of_pos (by positivity :0 < (1+u^2)^d)]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith [sq_nonneg u]))
#print axioms erat_int
#print axioms erat_decay
end AdS5CFT4.Localization.RectangleBorel
