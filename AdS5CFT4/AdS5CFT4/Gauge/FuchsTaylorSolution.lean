import AdS5CFT4.Gauge.FuchsTaylorSeries
import AdS5CFT4.Gauge.FuchsTaylorProduct
/-! Actual analytic existence for a finite-dimensional complex
linear regular singular system with nonresonant positive Taylor
orders. No abstract unspecified solution is postulated:
coefficients, convergence, evaluation, derivatives and the
operator equation have been independently established. -/
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Complex Finset Filter
open scoped BigOperators Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
theorem convolution_initial(A:ℕ→End E)(a:E)(K:A 0 a=0):
    convCoeff A (coeff A a) 0=0:=by rw [conv_zero,coeff_zero,K]
theorem convolution_next(A:ℕ→End E)(a:E)(n:ℕ)(U:IsUnit (shift (A 0) (n+1))):
    convCoeff A (coeff A a) (n+1)=seriesD (coeff A a) n:=by
  rw [conv_succ,←coeff_residual A a n U]
  unfold seriesD
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  push_cast
  rfl
theorem convolution_derivative(A:ℕ→End E)(a:E)(K:A 0 a=0)(U:∀n≥1,IsUnit (shift (A 0) n))
    {t:ℝ}(D:Summable (fun n:ℕ=>t^n • seriesD (coeff A a) n)):
    seriesEval (convCoeff A (coeff A a)) t=t • seriesEval (seriesD (coeff A a)) t:=by
  have T:∀n:ℕ,t^(n+1) • convCoeff A (coeff A a) (n+1)=t • (t^n • seriesD (coeff A a) n):=by
    intro n
    rw [convolution_next A a n (U _ (by omega)),pow_succ]
    rw [mul_comm,smul_smul]
  have S:Summable (fun n:ℕ=>t^n • convCoeff A (coeff A a) n):=by
    apply (summable_nat_add_iff 1).mp
    simp only [T]
    exact D.const_smul t
  unfold seriesEval
  rw [S.tsum_eq_zero_add,convolution_initial A a K,smul_zero,zero_add]
  simp_rw [T]
  exact D.tsum_const_smul t
theorem actual_fuchs_analytic_solution{f:ℝ→End E}{h:ℝ}(H:AnalyticAt ℝ f h)
    (U:∀n≥1,IsUnit (shift (f h) n))(a:E)(K:f h a=0):
    ∃y:ℝ→E,∃dy:ℝ→E,AnalyticAt ℝ y 0∧y 0=a∧∃δ>0,
      ∀t:ℝ,‖t‖<δ→HasDerivAt y (dy t) t∧t • dy t=f (h+t) (y t):=by
  obtain ⟨A,A0,M,R,MP,RP,B,ρ,ρp,HA⟩:=analytic_coefficients H
  have U0(n:ℕ)(hn:1≤n):IsUnit (shift (A 0) n):=by rw [A0];exact U n hn
  have K0:A 0 a=0:=by rw [A0];exact K
  obtain ⟨D,S,DP,SP,C⟩:=convergent_growth A a U0 M R MP RP B
  have S0:0<S:=by linarith
  let δ:=min ρ (min (1/(4*S)) (1/(2*R)))
  have δp:0<δ:=lt_min ρp (lt_min (by positivity) (by positivity))
  refine ⟨seriesEval (coeff A a),seriesEval (seriesD (coeff A a)),actual_series_analytic DP S0 C,
    (series_eval_zero _).trans (coeff_zero A a),δ,δp,?_⟩
  intro t ht
  have tρ:‖t‖<ρ:=ht.trans_le (min_le_left ..)
  have tS:‖t‖<1/(4*S):=ht.trans_le ((min_le_right ..).trans (min_le_left ..))
  have tR:‖t‖<1/(2*R):=ht.trans_le ((min_le_right ..).trans (min_le_right ..))
  have S1:2*S*‖t‖<1:=by
    have T:=(lt_div_iff₀ (by positivity:0<4*S)).mp tS
    nlinarith
  have R1:R*‖t‖<1:=by
    have T:=(lt_div_iff₀ (by positivity:0<2*R)).mp tR
    nlinarith
  have DS:Summable (fun n:ℕ=>t^n • seriesD (coeff A a) n):=
    series_summable (by positivity) (by positivity) (seriesD_bound DP S0 C) S1
  have HS:HasSum (fun n=>t^n • A n) (f (h+t)):=HA t tρ
  refine ⟨actual_series_deriv DP S0 C tS,?_⟩
  rw [←convolution_derivative A a K0 U0 DS,←eval_operator_product A (coeff A a) t
    (series_summable_norm MP RP B R1) (series_summable_norm DP S0 C (by nlinarith))]
  have V:seriesEval A t=f (h+t):=HS.tsum_eq
  rw [V]
#print axioms actual_fuchs_analytic_solution
end AdS5CFT4.Gauge.FuchsTaylor
