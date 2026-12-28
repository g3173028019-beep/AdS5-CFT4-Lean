import AdS5CFT4.Localization.AnnularPolynomialMeasure
import AdS5CFT4.Localization.WilsonLeakage
/-! # True exponential traces from polynomial moments at finite rank
Both source exponentials are tested in the original Weyl Gaussian
measure. For every fixed finite rank, all polynomial truncations and
their products are dominated by an actual Cartan exponential moment.
The two-trace covariance limit therefore precedes any rank limit. -/
noncomputable section
open MeasureTheory Finset Filter Real
open scoped Topology
namespace AdS5CFT4.Localization.Annular
open JointHermite MassLinear

def expCoeff(u:ℝ)(p:ℕ):ℝ:=u^p/(p.factorial:ℝ)

def expTrace(N:ℕ)(u:ℝ)(x:cartan N):ℝ:=∑i:Fin N,Real.exp ((u*scale N)*x i)

theorem exp_coeff_sum(y:ℝ):HasSum (expCoeff y) (Real.exp y):=by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

theorem exp_partial_point(u y:ℝ):
    Tendsto (fun D:ℕ↦polynomialTest D (expCoeff u) y) atTop (𝓝 (Real.exp (u*y))):=by
  have E(D:ℕ):polynomialTest D (expCoeff u) y=∑p∈range D,expCoeff (u*y) p:=by
    unfold polynomialTest expCoeff
    simp_rw [mul_pow]
    apply sum_congr rfl
    intro p _
    ring
  simp_rw [E]
  exact (exp_coeff_sum (u*y)).tendsto_sum_nat

theorem exp_partial_bound(D:ℕ)(u y:ℝ):
    |polynomialTest D (expCoeff u) y|≤Real.exp (|u| *  |y|):=by
  unfold polynomialTest
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have E(p:ℕ):|expCoeff u p*y^p|=expCoeff (|u| *  |y|) p:=by
    unfold expCoeff
    rw [abs_mul,abs_div,abs_pow,abs_pow,abs_of_nonneg (by positivity:(0:ℝ)≤p.factorial),mul_pow]
    ring
  simp_rw [E]
  have H:=exp_coeff_sum (|u| *  |y|)
  rw [←H.tsum_eq]
  exact H.summable.sum_le_tsum _ (fun p _↦by unfold expCoeff;positivity)

theorem exp_trace_bound(N:ℕ)(u:ℝ)(x:cartan N)(D:ℕ):
    |tracePolynomial N D (expCoeff u) x|≤(N:ℝ)*Real.exp (|u*scale N| * size x):=by
  rw [trace_polynomial_actual]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑_i:Fin N,Real.exp (|u*scale N| * size x):=by
      apply sum_le_sum
      intro i _
      refine (exp_partial_bound D u (scale N*x i)).trans ?_
      rw [abs_mul (scale N),←mul_assoc,←abs_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (coord_le x i) (abs_nonneg _))
    _=_:=by simp

theorem trace_partial_limit(N:ℕ)(u:ℝ)(x:cartan N):
    Tendsto (fun D:ℕ↦tracePolynomial N D (expCoeff u) x) atTop (𝓝 (expTrace N u x)):=by
  simp_rw [trace_polynomial_actual]
  unfold expTrace
  apply tendsto_finsetSum
  intro i _
  simpa only [mul_assoc] using exp_partial_point u (scale N*x i)

theorem exp_trace_int(N:ℕ)(u:ℝ):
    Integrable (expTrace N u) (weylMeasure N):=by
  have E(i:Fin N):Integrable (fun x:cartan N↦Real.exp ((u*scale N)*x i)) (weylMeasure N):=by
    have H:=finite_exp (singleSource i (u*scale N))
    have J(x:cartan N):lin (singleSource i (u*scale N)) x=(u*scale N)*x i:=by
      unfold lin singleSource
      simp [ite_mul]
    simp_rw [J] at H
    exact H
  exact integrable_finsetSum _ (fun i _↦E i)

theorem exp_trace_measure(N:ℕ)(N0:0<N)(u:ℝ):
    (∫x,expTrace N u x ∂weylMeasure N)/partition N=(N:ℝ)*wilson N (u*scale N):=by
  have E(i:Fin N):Integrable (fun x:cartan N↦Real.exp ((u*scale N)*x i)) (weylMeasure N):=by
    have H:=finite_exp (singleSource i (u*scale N))
    have J(x:cartan N):lin (singleSource i (u*scale N)) x=(u*scale N)*x i:=by
      unfold lin singleSource
      simp [ite_mul]
    simp_rw [J] at H
    exact H
  unfold expTrace wilson
  rw [integral_finsetSum _ (fun i _↦E i)]
  unfold sourceIntegral
  simp_rw [integral_weylMeasure,←sourceWeight_single]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne']

theorem exp_mean_limit(n:ℕ)(u:ℝ):
    Tendsto (fun D:ℕ↦polynomialMean n D (expCoeff u)) atTop
      (𝓝 ((n+2:ℝ)*wilson (n+2) (u*scale (n+2)))):=by
  let N:=n+2
  have H:Tendsto (fun D:ℕ↦∫x,tracePolynomial N D (expCoeff u) x ∂weylMeasure N) atTop
      (𝓝 (∫x,expTrace N u x ∂weylMeasure N)):=by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun x:cartan N↦(N:ℝ)*Real.exp (|u*scale N| * size x))
    · exact Eventually.of_forall (fun D↦(polynomial_trace_integrable n D (expCoeff u)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun D↦Eventually.of_forall (fun x↦by rw [Real.norm_eq_abs];exact exp_trace_bound N u x D))
    · exact (size_exp N (|u*scale N|)).const_mul _
    · exact Eventually.of_forall (trace_partial_limit N u)
  have E:=H.div_const (partition N)
  rw [exp_trace_measure N (by dsimp [N];omega) u] at E
  simpa [polynomialMean,N] using E

theorem exp_product_limit(n:ℕ)(u v:ℝ):
    Tendsto (fun D:ℕ↦(∫x,tracePolynomial (n+2) D (expCoeff u) x*
      tracePolynomial (n+2) D (expCoeff v) x ∂weylMeasure (n+2))/partition (n+2)) atTop
      (𝓝 (DoubleWilson.doubleTrace (n+2) (u*scale (n+2)) (v*scale (n+2)))):=by
  let N:=n+2
  have H:Tendsto (fun D:ℕ↦∫x,tracePolynomial N D (expCoeff u) x*
      tracePolynomial N D (expCoeff v) x ∂weylMeasure N) atTop
      (𝓝 (∫x,expTrace N u x*expTrace N v x ∂weylMeasure N)):=by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound:=fun x:cartan N↦(N:ℝ)^2*Real.exp ((|u*scale N|+|v*scale N|)*size x))
    · exact Eventually.of_forall (fun D↦(polynomial_trace_integrable n D (expCoeff u)).aestronglyMeasurable.mul
        (polynomial_trace_integrable n D (expCoeff v)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun D↦Eventually.of_forall (fun x↦by
        rw [Real.norm_eq_abs]
        change |tracePolynomial N D (expCoeff u) x*tracePolynomial N D (expCoeff v) x|≤_
        rw [abs_mul]
        have A:=mul_le_mul (exp_trace_bound N u x D) (exp_trace_bound N v x D) (abs_nonneg _) (by positivity)
        refine A.trans_eq ?_
        rw [add_mul,Real.exp_add]
        ring))
    · exact (size_exp N (|u*scale N|+|v*scale N|)).const_mul _
    · exact Eventually.of_forall (fun x↦(trace_partial_limit N u x).mul (trace_partial_limit N v x))
  have E:=H.div_const (partition N)
  have J:(∫x,expTrace N u x*expTrace N v x ∂weylMeasure N)/partition N=
      DoubleWilson.doubleTrace N (u*scale N) (v*scale N):=by
    rw [integral_weylMeasure,DoubleWilson.doubleTrace]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    unfold expTrace
    ring
  rw [J] at E
  exact E

def wilsonConnected(n:ℕ)(u v:ℝ):ℝ:=
  DoubleWilson.connected (n+2) (u*scale (n+2)) (v*scale (n+2))

theorem fixed_rank_wilson_limit(n:ℕ)(u v:ℝ):
    Tendsto (fun D:ℕ↦polynomialConnected n D (expCoeff u) (expCoeff v)) atTop
      (𝓝 (wilsonConnected n u v)):=by
  unfold polynomialConnected wilsonConnected DoubleWilson.connected
  simpa only [Nat.cast_add,Nat.cast_ofNat] using (exp_product_limit n u v).sub ((exp_mean_limit n u).mul (exp_mean_limit n v))

#print axioms fixed_rank_wilson_limit
end AdS5CFT4.Localization.Annular
