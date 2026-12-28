import AdS5CFT4.Localization.GapBorelZeroMomentBase
/-! # Actual unweighted radial moments of the constructed Borel kernel
When n < m, both shells have a genuine positive-axis L¹ bound. A
different real primitive t^{n+1}/(1+t)^{m+1} yields the exact
(n+1) rather than (n+1/2) recurrence, with vanishing endpoints.
-/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.GapBorel

theorem shell_t_bound(n m:ℕ)(H:n < m){t:ℝ}(T:0 ≤ t):
    shell n m t ≤ ((1+t)^2)⁻¹:=by
  unfold shell
  have P:0<1+t:=by positivity
  calc
    _ ≤ (1+t)^n/(1+t)^(m+1):=div_le_div_of_nonneg_right (pow_le_pow_left₀ T (by linarith) _) (by positivity)
    _ ≤ (1+t)^n/(1+t)^(n+2):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith:1 ≤ 1+t) (by omega))
    _=_:=by rw [pow_add];field_simp [P.ne']

theorem shell_t_int(n m:ℕ)(H:n < m):IntegrableOn (shell n m) (Ioi (0:ℝ)):=by
  apply integrable_inv_one_add_sq.integrableOn.mono' (by apply Measurable.aestronglyMeasurable;unfold shell;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  have T':0 ≤ t:=T.out.le
  rw [Real.norm_eq_abs,abs_of_nonneg (shell_nonneg n m T')]
  apply (shell_t_bound n m H T').trans
  rw [←one_div,←one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith

def tPr(n m:ℕ)(t:ℝ):ℝ:=t^(n+1)/(1+t)^(m+1)

theorem tPr_deriv(n m:ℕ){t:ℝ}(T:0 ≤ t):
    HasDerivAt (tPr n m)
      ((n+1:ℝ)*shell n m t-(m+1:ℝ)*shell (n+1) (m+1) t) t:=by
  have P:0<1+t:=by positivity
  have A:HasDerivAt (fun t:ℝ↦1+t) 1 t:=by
    convert ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id' t)) using 1
    norm_num
  unfold tPr
  apply ((hasDerivAt_pow (n+1) t).fun_div (A.pow (m+1)) (pow_ne_zero _ P.ne')).congr_deriv
  unfold shell
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one,Pi.pow_apply]
  simp only [pow_succ]
  field_simp [P.ne'] <;>ring

theorem tPr_bound(n m:ℕ)(H:n < m){t:ℝ}(T:0 ≤ t):‖tPr n m t‖ ≤ (1+t)⁻¹:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold tPr;positivity)]
  exact shell_base_bound (n+1) m (by omega) T

theorem tPr_decay(n m:ℕ)(H:n < m):Tendsto (tPr n m) atTop (𝓝 0):=by
  have A:Tendsto (fun t:ℝ↦(1+t)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
  apply squeeze_zero_norm' _ A
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t T
  exact tPr_bound n m H T

theorem t_recurrence(n m:ℕ)(H:n < m):
    (n+1:ℝ)*(∫t in Ioi (0:ℝ),shell n m t)=(m+1:ℝ)*(∫t in Ioi (0:ℝ),shell (n+1) (m+1) t):=by
  have A:IntegrableOn (fun t:ℝ↦(n+1:ℝ)*shell n m t) (Ioi 0):=(shell_t_int n m H).const_mul _
  have B:IntegrableOn (fun t:ℝ↦(m+1:ℝ)*shell (n+1) (m+1) t) (Ioi 0):=
    (shell_t_int (n+1) (m+1) (by omega)).const_mul _
  have J:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ))
    (fun t T↦tPr_deriv n m T.out) (A.sub B) (tPr_decay n m H)
  rw [integral_sub A B,integral_const_mul,integral_const_mul] at J
  simp [tPr] at J
  linarith only [J]
#print axioms t_recurrence
end AdS5CFT4.Localization.GapBorel
