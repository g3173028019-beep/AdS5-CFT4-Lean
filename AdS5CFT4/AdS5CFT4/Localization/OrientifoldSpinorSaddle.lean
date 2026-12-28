import AdS5CFT4.Localization.Semicircle
import AdS5CFT4.Localization.OrientifoldRP4Probe
/-! # Selected planar spinor saddle and independent projective D5
The semicircle free-energy saddle for the spinor character is supplied
as the physical large-rank identification of Giombi--Offertaler
Eq.2.37 (NOT the claim that an arbitrary log can be moved inside the
finite-rank expectation). Evaluate its actual strong-source limit
with a uniform error bound, then compare it to the independently
measured projective D5 coefficient. Keep the order N→∞ before
strong coupling; fixed finite rank is a different limit.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS5CFT4.Localization.OrientifoldSpinorSaddle

theorem logcosh_bounds(x:ℝ):
    |x|-log 2 ≤ log (cosh x) ∧ log (cosh x) ≤ |x|:=by
  rw [←cosh_abs x,cosh_eq]
  have P:0<exp |x|/2:=by positivity
  have Q:0<(exp |x|+exp (-|x|))/2:=by positivity
  have A:exp |x|/2≤(exp |x|+exp (-|x|))/2:=by linarith [exp_pos (-|x|)]
  have B:(exp |x|+exp (-|x|))/2≤exp |x|:=by
    linarith [exp_le_exp.mpr (show -|x|≤|x| by linarith [abs_nonneg x])]
  have C:=Real.strictMonoOn_log.monotoneOn (show exp |x|/2∈Ioi (0:ℝ) from P) (show (exp |x|+exp (-|x|))/2∈Ioi (0:ℝ) from Q) A
  have D:=Real.strictMonoOn_log.monotoneOn (show (exp |x|+exp (-|x|))/2∈Ioi (0:ℝ) from Q) (show exp |x|∈Ioi (0:ℝ) from exp_pos _) B
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at C
  rw [log_exp] at D
  exact ⟨C,D⟩

theorem semicircle_abs:semicircle abs=8/(3*π):=by
  set f:=fun y:ℝ↦sqrt (4-y^2)*|y|
  have C:Continuous f:=by unfold f;fun_prop
  have H:∀y:ℝ,f (-y)=f y:=by intro y;unfold f;simp
  have L:(∫y in (-2:ℝ)..0,f y)=∫y in (0:ℝ)..2,f y:=by
    have D:=intervalIntegral.integral_comp_neg f (a:=0) (b:=2)
    simp only [neg_zero] at D
    rw [show (fun x↦f (-x))=f from funext H] at D
    exact D.symm
  have F:(∫y in (0:ℝ)..2,f y)=8/3:=by
    have G:(∫y in (0:ℝ)..2,f y)=∫y in (0:ℝ)..2,y*sqrt (4-y^2):=by
      apply intervalIntegral.integral_congr
      intro y Y
      rw [uIcc_of_le (by norm_num:0≤(2:ℝ))] at Y
      unfold f
      rw [abs_of_nonneg Y.1,mul_comm]
    rw [G]
    -- continuous primitive of (4-y²)^(3/2) on the positive interval,
    -- its derivative exists on the interior, including no square-root
    -- derivative at the endpoint where the argument vanishes.
    let ant:ℝ→ℝ:=fun y↦-(sqrt (4-y^2))^3/3
    have A:Continuous ant:=by unfold ant;fun_prop
    have D:∀y∈Ioo (0:ℝ) 2,HasDerivAt ant (y*sqrt (4-y^2)) y:=by
      intro y Y
      have P:0<4-y^2:=by nlinarith [mul_pos (sub_pos.mpr Y.2) (show 0<2+y by linarith [Y.1])]
      have K:=((hasDerivAt_const y (4:ℝ)).sub ((hasDerivAt_id' y).pow 2)).sqrt P.ne'
      have K':= ((K.pow 3).neg).div_const 3
      convert K' using 1
      simp only [Nat.cast_ofNat, Nat.reduceSubDiff, one_mul, pow_one, zero_sub]
      simp only [Pi.sub_apply,Pi.pow_apply]
      field_simp [(sqrt_pos.mpr P).ne']
      <;>nlinarith [sq_sqrt P.le]
    have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num:0≤(2:ℝ))
      A.continuousOn D (by apply Continuous.intervalIntegrable;fun_prop)
    norm_num [ant,show sqrt (4:ℝ)=2 by norm_num] at I
    exact I
  unfold semicircle
  change (1/(2*π))*(∫y in (-2:ℝ)..2,f y)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable (-2) 0) (C.intervalIntegrable 0 2),L,F]
  field_simp [Real.pi_ne_zero]
  <;>ring

theorem semicircle_mono{f g:ℝ→ℝ}(F:Continuous f)(G:Continuous g)(H:∀x,f x≤g x):semicircle f ≤ semicircle g:=by
  unfold semicircle
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_sqrt.comp (by fun_prop)).mul F |>.intervalIntegrable ..)
    ((continuous_sqrt.comp (by fun_prop)).mul G |>.intervalIntegrable ..)
  exact fun x _↦mul_le_mul_of_nonneg_left (H x) (sqrt_nonneg _)
theorem semicircle_scale(c:ℝ)(f:ℝ→ℝ):semicircle (fun x↦c*f x)=c*semicircle f:=by
  unfold semicircle
  simp_rw [mul_left_comm _ c]
  rw [intervalIntegral.integral_const_mul]
  ring
theorem semicircle_shift(c:ℝ){f:ℝ→ℝ}(F:Continuous f):semicircle (fun x↦f x+c)=semicircle f+c:=by
  unfold semicircle
  simp_rw [mul_add]
  have I:IntervalIntegrable (fun y:ℝ↦sqrt (4-y^2)*f y) volume (-2) 2:=by
    apply Continuous.intervalIntegrable;fun_prop
  have J:IntervalIntegrable (fun y:ℝ↦sqrt (4-y^2)*c) volume (-2) 2:=by
    apply Continuous.intervalIntegrable;fun_prop
  rw [intervalIntegral.integral_add I J,intervalIntegral.integral_mul_const]
  have H:=semicircle_mass
  unfold semicircle at H
  simp only [mul_one] at H
  calc _ = (1/(2*π))*(∫y in (-2:ℝ)..2,sqrt (4-y^2)*f y)+c*((1/(2*π))*(∫y in (-2:ℝ)..2,sqrt (4-y^2))) := by ring
       _ = _ := by rw [H,mul_one]

/-- Physical full-dimension N=2n and eigenvalue radius µ=L²/α′,
so argument µ x/4 on the radius-2 normalized semicircle. -/
def logDensity(μ:ℝ):ℝ:=semicircle (fun y↦log (cosh (μ*y/4)))
theorem actual_bound{μ:ℝ}(M:0≤μ):
    2*μ/(3*π)-log 2≤logDensity μ ∧ logDensity μ≤2*μ/(3*π):=by
  have C:Continuous (fun y:ℝ↦log (cosh (μ*y/4))):=by
    fun_prop (disch:=intro x;exact (cosh_pos _).ne')
  have A(y:ℝ):|μ*y/4|=(μ/4)*|y|:=by rw [show μ*y/4=μ/4*y by ring,abs_mul,abs_of_nonneg (by positivity)]
  have H1:=semicircle_mono (f:=fun y↦(μ/4)*|y|-log 2) (g:=fun y↦log (cosh (μ*y/4))) (by fun_prop) C
    (fun y↦by rw [←A];exact (logcosh_bounds _).1)
  have H2:=semicircle_mono (f:=fun y↦log (cosh (μ*y/4))) (g:=fun y↦(μ/4)*|y|) C (by fun_prop)
    (fun y↦by rw [←A];exact (logcosh_bounds _).2)
  rw [show (fun y:ℝ↦(μ/4)*|y|-log 2)=(fun y↦(μ/4)*|y|+(-log 2)) by funext y;ring,
    semicircle_shift _ (by fun_prop),semicircle_scale,semicircle_abs] at H1
  rw [semicircle_scale,semicircle_abs] at H2
  have K:(μ/4)*(8/(3*π))=2*μ/(3*π):=by ring
  rw [K] at H1 H2
  exact ⟨by simpa [logDensity,sub_eq_add_neg] using H1,by simpa [logDensity] using H2⟩
theorem saddle_strong:Tendsto (fun μ:ℝ↦logDensity μ/μ) atTop (𝓝 (2/(3*π))) :=by
  have H:=((tendsto_const_nhds (x:=(2/(3*π):ℝ))).sub (tendsto_inv_atTop_zero.const_mul (log 2)))
  rw [mul_zero,sub_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with μ M
    have D:=(div_le_div_of_nonneg_right (actual_bound M.le).1 M.le)
    convert D using 1 <;>field_simp [M.ne',Real.pi_ne_zero] <;>ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with μ M
    have D:=(div_le_div_of_nonneg_right (actual_bound M.le).2 M.le)
    convert D using 1 <;>field_simp [M.ne',Real.pi_ne_zero] <;>ring

theorem normalized_classical_dictionary{L gs α r R N5:ℝ}(L0:0<L)(G:0<gs)(A:0<α)
    (r0:0<r)(R0:0<R)(N:0<N5)
    (F:OrientifoldFluxDictionary.measuredFlux gs 1 (L^4) r r0=(2*π)^4*α^2*N5):
    Tendsto (fun ε↦OrientifoldRP4Probe.logWeight L gs α R ε/(N5*(L^2/α))) (𝓝[>] (0:ℝ))
    (𝓝 (2/(3*π))) :=by
  have T:=(OrientifoldRP4Probe.classical_spinor_exponent L0 G A r0 R0 F).div_const (N5*(L^2/α))
  convert T using 1
  field_simp [Real.pi_ne_zero,A.ne',N.ne',L0.ne']
  <;>ring
#print axioms semicircle_abs
#print axioms actual_bound
#print axioms saddle_strong
#print axioms normalized_classical_dictionary
end AdS5CFT4.Localization.OrientifoldSpinorSaddle
