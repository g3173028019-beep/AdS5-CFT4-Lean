import AdS5CFT4.Gauge.CompactLinearDysonStep
/-! Actual arbitrary finite-band linear ODE evolution from
the convergent Dyson series and its termwise ordinary
derivative. No continuation across a singular endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactLinear
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem dyson_major_uniform{E0 M:ℝ}(ep:0≤E0)(mp:0≤M){l r0 u r:ℝ}
    (R0:r0∈Icc l u)(R:r∈Icc l u)(n:ℕ):
    dysonMajor E0 M r0 n r≤E0*(M*(u-l))^n/(n.factorial:ℝ):=by
  have T:|r-r0|≤u-l:=abs_le.mpr ⟨by linarith [R0.2,R.1],by linarith [R.2,R0.1]⟩
  unfold dysonMajor
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ E0*M^n*(u-l)^n:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) T _) (by positivity)
    _ = _:=by ring
def dysonEval(A:ℝ→End E)(r0:ℝ)(a:E)(r:ℝ):E:=a+∑'n:ℕ,dysonStep A r0 a (n+1) r
theorem dyson_eval_initial(A:ℝ→End E)(r0:ℝ)(a:E):dysonEval A r0 a r0=a:=by
  simp [dysonEval,dyson_step_zero]
theorem dyson_summable{A:ℝ→End E}(H:Continuous A){l r0 u r:ℝ}(H0:r0∈Icc l u)(R:r∈Icc l u)
    (a:E){M:ℝ}(mp:0≤M)(B:∀r∈Icc l u,‖A r‖≤M):
    Summable (fun n:ℕ=>dysonStep A r0 a n r):=by
  apply Summable.of_norm_bounded (f:=fun n:ℕ=>dysonStep A r0 a n r)
    ((Real.summable_pow_div_factorial (M*(u-l))).mul_left ‖a‖)
  intro n
  exact (dyson_actual_bound H H0 a mp B n r R).trans
    ((dyson_major_uniform (norm_nonneg _) mp H0 R n).trans_eq (by ring))
def dysonDerivativeMajor(a:E)(M l u:ℝ)(n:ℕ):ℝ:=M*‖a‖*((M*(u-l))^n/(n.factorial:ℝ))
theorem dyson_deriv_major{A:ℝ→End E}(H:Continuous A){l r0 u:ℝ}(H0:r0∈Icc l u)
    (a:E){M:ℝ}(mp:0≤M)(B:∀r∈Icc l u,‖A r‖≤M)(n:ℕ){r:ℝ}(R:r∈Icc l u):
    ‖A r (dysonStep A r0 a n r)‖≤dysonDerivativeMajor a M l u n:=by
  have F:‖dysonStep A r0 a n r‖≤‖a‖*(M*(u-l))^n/(n.factorial:ℝ):=
    (dyson_actual_bound H H0 a mp B n r R).trans (dyson_major_uniform (norm_nonneg _) mp H0 R n)
  exact ((A r).le_opNorm _).trans ((mul_le_mul (B r R) F (norm_nonneg _) mp).trans_eq (by unfold dysonDerivativeMajor;ring))
theorem dyson_deriv_major_summable(a:E)(M l u:ℝ):Summable (dysonDerivativeMajor a M l u):=
  (Real.summable_pow_div_factorial (M*(u-l))).mul_left (M*‖a‖)
#print axioms dyson_deriv_major
end AdS5CFT4.Gauge.CompactLinear
