import AdS5CFT4.Localization.EqualDefectLogLimit
/-! Only the R-rank-one selected logarithm is needed to read the
lowest-twist long superprimary datum. Its regular correction is
constant in the angle, so the true projection works for every
positive transverse spin, including spin one. -/
noncomputable section
open Real Polynomial Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect.Equal

lemma project_rational_const {s:ℕ}(S:0<s){r:ℝ}(R:0<r)(H:r<1)(c b:ℝ):
    spinProject s (fun x=>c/(angularD r x)+b)=c*r^s*radialAngular s r/angularMass s:=by
  have D:Continuous (angularD r):=continuous_const.sub (continuous_id.const_mul _)
  have J:IntervalIntegrable (fun x=>angP s x/(angularD r x)) volume 0 1:=by
    have C:ContinuousOn (fun x:ℝ=>angP s x/(angularD r x)) (Icc 0 1):=
      (angP_cont s).continuousOn.div D.continuousOn (fun x X=>(angularD_pos R.le H X.2).ne')
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le zero_le_one] using C
  have M:IntervalIntegrable (fun x=>angP s x*(C b:ℝ[X]).eval x) volume 0 1:=
    ((angP_cont s).mul (Polynomial.continuous _)).intervalIntegrable 0 1
  have P:∀x:ℝ,angP s x*(c/angularD r x+b)=
      c*(angP s x/angularD r x)+angP s x*(C b:ℝ[X]).eval x:=by
    intro x;rw [eval_C];ring
  unfold spinProject
  simp_rw [P]
  have L:(C b:ℝ[X]).natDegree<s:=by simpa
  rw [intervalIntegral.integral_add (J.const_mul c) M,intervalIntegral.integral_const_mul,
    polynomial_measure _ _ L.le,coeff_eq_zero_of_natDegree_lt L,zero_mul,add_zero]
  change c*angularPole s r/((4:ℝ)^s*angularMass s)=_
  rw [angular_pole_exact R.le H,mul_pow]
  field_simp [(angularMass_pos s).ne']

theorem rank_one_log_projection {s:ℕ}(S:0<s){r:ℝ}(R:0<r)(H:r<1):
    spinProject s (log1 r)=(coef1 r+2*coef2 r)*r^s*radialAngular s r/angularMass s:=by
  have A:spinProject s (log1 r)=spinProject s (fun x↦(coef1 r+2*coef2 r)/angularD r x+low1 r):=by
    apply project_affine_congr
    intro x X
    unfold log1
    rw [(literal_log_split R.le H X).1,(literal_log_split R.le H X).2.1]
    ring
  rw [A,project_rational_const S R H]

theorem all_positive_spin_one_limit {s:ℕ}(S:0<s):
    Tendsto (fun r:ℝ =>spinProject s (fun x=>chan1 r x-reg1 r x)/(r^(s+2)*log r))
      (𝓝[>] (0:ℝ)) (𝓝 (-2)):=by
  have T:=(kt1_limit.mul (radial_angular_limit s)).div_const (angularMass s)
  have E:(-2*angularMass s)/angularMass s=(-2:ℝ):=by field_simp [(angularMass_pos s).ne']
  rw [E] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with r R
  have M:angularMass s≠0:=(angularMass_pos s).ne'
  have L:log r≠0:=(Real.log_neg R.1 R.2).ne
  have U:1-r^2≠0:=by nlinarith [mul_pos (sub_pos.mpr R.2) (show 0<1+r by linarith [R.1])]
  change kt1 r*radialAngular s r/angularMass s=_
  rw [(actual_log_difference R.1 R.2 s).2.1,rank_one_log_projection S R.1 R.2,Real.log_pow]
  unfold kt1 coef1 coef2
  norm_num
  rw [pow_add]
  field_simp [M,L,U,R.1.ne',pow_ne_zero s R.1.ne']
  <;>ring

#print axioms rank_one_log_projection
#print axioms all_positive_spin_one_limit
end AdS5CFT4.Localization.UnequalDefect.Equal
