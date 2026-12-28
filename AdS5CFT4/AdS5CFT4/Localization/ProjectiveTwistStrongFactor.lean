import AdS5CFT4.Localization.ProjectiveTwistFactor
import AdS5CFT4.Localization.ProjectiveCrosscapRankTwo
/-! Both true twisted RP^4 one-eigenvalue factors, after scaling
a=σx, σ→+∞, have the same limiting weight 2|x|. A global bound
keeps the small-x region near a=0, so no uniform coth≈1 in x
is assumed. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.ProjectiveTwist
theorem residual_even(e:Bool)(a:ℝ):residual e (-a)=residual e a:=by
  unfold residual kernel
  rw [ProjectiveCrosscap.q_even,mul_neg,cosh_neg]
theorem weight_even(e:Bool)(a:ℝ):weight e (-a)=weight e a:=by
  unfold weight
  rw [residual_even,pow_mul,neg_sq,←pow_mul]
theorem weight_abs(e:Bool)(a:ℝ):weight e |a|=weight e a:=by
  by_cases A:0≤a
  · rw [abs_of_nonneg A]
  · rw [abs_of_neg (lt_of_not_ge A),weight_even]
theorem weight_nonneg(e:Bool)(a:ℝ):0 ≤ weight e a:=by
  unfold weight
  rw [pow_mul]
  exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (residual_pos _ _).le
theorem plus_error {a:ℝ}(A:0<a):
    weight false a=2*a+4*a/(exp (2*π*a)-1):=by
  have S:sinh (π*a)≠0:=(sinh_pos_iff.mpr (mul_pos pi_pos A)).ne'
  have P:1<exp (2*π*a):=one_lt_exp_iff.mpr (by positivity)
  rw [original_factor false A.ne']
  simp only [Bool.false_eq_true,if_false]
  rw [cosh_eq,sinh_eq,show 2*π*a=(π*a)+(π*a) by ring,exp_add,exp_neg]
  have E:exp (π*a)*exp (π*a)-1≠0:=by rw [←exp_add,show π*a+π*a=2*π*a by ring];exact sub_ne_zero.mpr (ne_of_gt P)
  field_simp [S,(exp_pos (π*a)).ne',E,A.ne']
  ring_nf
  have V:-1+exp (a*π)^2≠0:=by
    rw [pow_two,←exp_add,show a*π+a*π=2*π*a by ring]
    linarith
  field_simp [V]
  <;>ring
theorem minus_error {a:ℝ}(A:0<a):
    weight true a=2*a-4*a/(exp (2*π*a)+1):=by
  rw [original_factor true A.ne']
  simp only [if_true]
  rw [tanh_eq_sinh_div_cosh,cosh_eq,sinh_eq,show 2*π*a=(π*a)+(π*a) by ring,exp_add,exp_neg]
  field_simp [(exp_pos (π*a)).ne']
  ring
theorem plus_diff_le {a:ℝ}(A:0<a):4*a/(exp (2*π*a)-1)≤2/π:=by
  have H:0<exp (2*π*a)-1:=sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  apply (div_le_iff₀ H).mpr
  have T:=add_one_le_exp (2*π*a)
  field_simp [pi_ne_zero]
  rw [show a*2*π=2*π*a by ring]
  linarith
theorem minus_diff_le {a:ℝ}(A:0<a):4*a/(exp (2*π*a)+1)≤2/π:=by
  apply (div_le_iff₀ (by positivity)).mpr
  have T:=add_one_le_exp (2*π*a)
  field_simp [pi_ne_zero]
  rw [show a*2*π=2*π*a by ring]
  linarith
theorem strong_error (e:Bool)(a:ℝ):abs (weight e a-2 * |a|) ≤ 2/π:=by
  rw [←weight_abs e a]
  by_cases D:a=0
  · subst a
    cases e <;> simp [weight,residual_zero,abs_of_nonneg (show 0≤2/π by positivity)] <;> try positivity
  have P:0 < |a| := abs_pos.mpr D
  cases e
  · rw [plus_error P,add_sub_cancel_left,abs_of_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))))]
    exact plus_diff_le P
  · rw [minus_error P,sub_sub_cancel_left,abs_neg,abs_of_nonneg (by positivity)]
    exact minus_diff_le P
def strongFactor(σ:ℝ)(e:Bool)(x:ℝ):ℝ:=weight e (σ*x)/σ
theorem strong_bound {σ:ℝ}(S:0<σ)(e:Bool)(x:ℝ):abs (strongFactor σ e x-2 * |x|) ≤ 2/(π*σ):=by
  have H:=strong_error e (σ*x)
  rw [abs_mul,abs_of_pos S] at H
  unfold strongFactor
  rw [show weight e (σ*x)/σ-2 * |x|=(weight e (σ*x)-2*(σ * |x|))/σ by field_simp [S.ne'] <;> ring,
    abs_div,abs_of_pos S]
  calc
    _≤(2/π)/σ:=div_le_div_of_nonneg_right H S.le
    _=_:=by ring
theorem strong_limit(e:Bool)(x:ℝ):Tendsto (fun σ:ℝ↦strongFactor σ e x) atTop (𝓝 (2 * |x|)):=by
  apply Metric.tendsto_atTop.mpr
  intro ε E
  refine ⟨max 1 (2/(π*ε)+1),fun σ S↦?_⟩
  have P:0<σ:=lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans S)
  rw [Real.dist_eq]
  apply (strong_bound P e x).trans_lt
  apply (div_lt_iff₀ (mul_pos pi_pos P)).mpr
  have H:2/(π*ε)<σ:=lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans S)
  exact (by nlinarith only [(div_lt_iff₀ (mul_pos pi_pos E)).mp H])
#print axioms strong_error
#print axioms strong_limit
end AdS5CFT4.Localization.ProjectiveTwist
