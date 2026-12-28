import AdS5CFT4.Localization.GapBorelL1
/-! # Actual zero-Gaussian rational moments
For b ≤ m the shell r^{2b}/(1+r²)^{m+1} is Lebesgue integrable.
The derivative of its odd primitive factor r^{2b+1}/(1+r²)^{m+1}
has both finite limits zero, giving the exact zero-cost integration
by parts relation. This supplies the true constant-weight zero
mode for the independent all-rank Borel construction.
-/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.GapBorel
open DGWThreeIBP

theorem shell_base_bound(n m:ℕ)(H:n  ≤  m){t:ℝ}(T:0  ≤  t):
    shell n m t ≤ (1+t)⁻¹:=by
  unfold shell
  have P:0<1+t:=by positivity
  calc
    _ ≤ (1+t)^n/(1+t)^(m+1):=div_le_div_of_nonneg_right (pow_le_pow_left₀ T (by linarith) _) (by positivity)
    _ ≤ (1+t)^n/(1+t)^(n+1):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith:1 ≤ 1+t) (by omega))
    _=_:=by rw [pow_succ];field_simp [P.ne']

theorem shell_int(n m:ℕ)(H:n ≤ m):
    Integrable (fun r:ℝ↦shell n m (r^2)):=by
  apply integrable_inv_one_add_sq.mono' (by apply Measurable.aestronglyMeasurable;unfold shell;fun_prop)
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_of_nonneg (shell_nonneg n m (sq_nonneg r))]
  exact shell_base_bound n m H (sq_nonneg r)

def pr(n m:ℕ)(r:ℝ):ℝ:=r*shell n m (r^2)

theorem pr_bound(n m:ℕ)(H:n ≤ m){r:ℝ}(R:r≠0):‖pr n m r‖ ≤ |r|⁻¹:=by
  rw [pr,Real.norm_eq_abs,abs_mul,abs_of_nonneg (shell_nonneg n m (sq_nonneg r))]
  calc
    _ ≤ |r| *(1+r^2)⁻¹:=mul_le_mul_of_nonneg_left (shell_base_bound n m H (sq_nonneg r)) (abs_nonneg r)
    _ ≤ |r| *(r^2)⁻¹:=by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg r)
      exact inv_anti₀ (by positivity) (by linarith)
    _=_:=by rw [←sq_abs];field_simp [(abs_pos.mpr R).ne'] <;>ring

theorem pr_top(n m:ℕ)(H:n ≤ m):Tendsto (pr n m) atTop (𝓝 0):=by
  apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r R
  exact pr_bound n m H (by linarith)

theorem pr_bottom(n m:ℕ)(H:n ≤ m):Tendsto (pr n m) atBot (𝓝 0):=by
  apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop)
  filter_upwards [eventually_le_atBot (-1:ℝ)] with r R
  exact pr_bound n m H (by linarith)

theorem w_zero(n m:ℕ)(r:ℝ):
    w 0 (2*n) (m+1) r=shell n m (r^2):=by
  unfold w shell e den
  rw [pow_mul]
  simp

theorem pr_deriv(n m:ℕ)(r:ℝ):
    HasDerivAt (pr n m)
      ((2*(n:ℝ)+1)*shell n m (r^2)-2*(m+1:ℝ)*shell (n+1) (m+1) (r^2)) r:=by
  have A:=actual_derivative 0 (2*n) m r
  have E:w 0 (2*n+1) (m+1)=pr n m:=by
    funext r;unfold w pr shell e den
    rw [pow_succ r (2*n),pow_mul r 2 n]
    simp;ring
  rw [E,w_zero,show 2*n+2=2*(n+1) by omega,w_zero] at A
  simpa using A

theorem zero_recurrence(n m:ℕ)(H:n ≤ m):
    ((n:ℝ)+1/2)*(∫r:ℝ,shell n m (r^2))=(m+1:ℝ)*(∫r:ℝ,shell (n+1) (m+1) (r^2)):=by
  have A:Integrable (fun r:ℝ↦(2*(n:ℝ)+1)*shell n m (r^2)):=(shell_int n m H).const_mul _
  have B:Integrable (fun r:ℝ↦2*(m+1:ℝ)*shell (n+1) (m+1) (r^2)):=
    (shell_int (n+1) (m+1) (by omega)).const_mul _
  have J:=integral_of_hasDerivAt_of_tendsto (pr_deriv n m) (A.sub B) (pr_bottom n m H) (pr_top n m H)
  rw [integral_sub A B,integral_const_mul,integral_const_mul,sub_self] at J
  linarith only [J]
#print axioms zero_recurrence
end AdS5CFT4.Localization.GapBorel
