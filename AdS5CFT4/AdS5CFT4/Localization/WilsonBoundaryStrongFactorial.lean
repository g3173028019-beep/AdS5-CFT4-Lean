import AdS5CFT4.Localization.WilsonBoundaryEulerFactorial
/-! Actual all-positive-integer-charge strong dressing normalization.
The constant has been derived from real Cauchy averages and Euler
cells, not imported from the source's Gamma expression. -/
noncomputable section
open Real Complex Set MeasureTheory Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

lemma exp_constant(a:ℕ)(A:0<a):
    Real.exp (strongConstant a)=(a:ℝ)^(2*a)/(Real.exp (2*a)*(a.factorial:ℝ)^2):=by
  rw [strongConstant_factorial a A,show 2*((a:ℝ)*Real.log a-a-Real.log (a.factorial:ℝ))=
      (2*a:ℕ)*Real.log a-(2*(a:ℝ)+2*Real.log (a.factorial:ℝ)) by push_cast;ring,
    Real.exp_sub,Real.exp_add,Real.exp_natCast_mul,Real.exp_log (by exact_mod_cast A),
    show 2*Real.log (a.factorial:ℝ)=(2:ℕ)*Real.log (a.factorial:ℝ) by norm_num,
    Real.exp_natCast_mul,Real.exp_log (by exact_mod_cast Nat.factorial_pos a)]

theorem exact_strong_dressing(a:ℕ)(A:0<a):
    Tendsto (fun g:ℝ=>signedF g a/g^(2*a)) atTop
      (𝓝 ((8:ℝ)^(2*a)/(Real.exp (2*a)*(a.factorial:ℝ)^2))):=by
  have H:=((source_power_strong a A).const_mul ((8/(a:ℝ))^(2*a)))
  rw [exp_constant a A] at H
  have A':(a:ℝ)≠0:=by exact_mod_cast A.ne'
  have E:((8/(a:ℝ))^(2*a))*((a:ℝ)^(2*a)/(Real.exp (2*a)*(a.factorial:ℝ)^2))=
      (8:ℝ)^(2*a)/(Real.exp (2*a)*(a.factorial:ℝ)^2):=by
    rw [div_pow]
    field_simp [pow_ne_zero _ A']
  rw [E] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  change (8/(a:ℝ))^(2*a)*(signedF g a/(8*g/a)^(2*a))=_
  rw [show 8*g/(a:ℝ)=(8/a)*g by ring,mul_pow]
  have B:(8/(a:ℝ))^(2*a)≠0:=pow_ne_zero _ (div_ne_zero (by norm_num) A')
  field_simp [B,pow_ne_zero (2*a) G.ne']

theorem first_charge_dressing:
    Tendsto (fun g:ℝ=>signedF g 1/g^2) atTop (𝓝 (64/Real.exp 2)):=by
  norm_num at *
  have H:=exact_strong_dressing 1 Nat.one_pos
  norm_num at H ⊢
  exact H

#print axioms exact_strong_dressing
#print axioms first_charge_dressing
end AdS5CFT4.Localization.BoundaryDressing
