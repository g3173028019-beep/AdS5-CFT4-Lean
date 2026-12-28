import AdS5CFT4.Localization.BoundaryShapeProfileLimits
/-! True synchronized large-flavour weight limit from the actual
log-cosh quadratic derivative. This is a mathematical input to
the moving-rank moments; no differentiation of the large-n
error bound in Waddell Eq.6.32. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryMatter

theorem sinh_half_slope:Tendsto (fun x:ℝ↦sinh (x/2)/x) (𝓝[>] 0) (𝓝 (1/2)):=by
  have D:HasDerivAt (fun x:ℝ↦sinh (x/2)) (1/2) 0:=by
    convert ((hasDerivAt_id' (0:ℝ)).div_const 2).sinh using 1
    norm_num
  simpa only [smul_eq_mul,zero_add,zero_div,sinh_zero,sub_zero,inv_mul_eq_div] using D.tendsto_slope_zero_right

theorem cosh_half(x:ℝ):cosh x=1+2*(sinh (x/2))^2:=by
  calc cosh x = cosh (x/2+x/2) := by congr 1;ring
    _ = _ := by rw [cosh_add];nlinarith [cosh_sq_sub_sinh_sq (x/2)]

theorem log_cosh_slope:Tendsto (fun x:ℝ↦log (cosh x)/x^2) (𝓝[>] 0) (𝓝 (1/2)):=by
  have P:Tendsto (fun x:ℝ↦2*(sinh (x/2))^2) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have C:ContinuousAt (fun x:ℝ↦2*(sinh (x/2))^2) 0:=by fun_prop
      have V:Tendsto (fun x:ℝ↦2*(sinh (x/2))^2) (𝓝 0) (𝓝 0):=by simpa using C.tendsto
      exact V.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x X
      change 0<x at X
      change 0 < 2*(sinh (x/2))^2
      exact mul_pos (by norm_num) (pow_pos (sinh_pos_iff.mpr (by positivity)) _)
  have A:=(AdS5CFT4.Localization.BoundaryShape.log_slope.comp P).mul ((sinh_half_slope.pow 2).const_mul 2)
  norm_num at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with x X
  change 0<x at X
  try simp only [Function.comp_apply]
  have S:0<sinh (x/2):=sinh_pos_iff.mpr (by positivity)
  rw [cosh_half]
  field_simp [X.ne',S.ne'] <;> ring

-- This normalized boundary weight differs from the physical
-- (2 cosh)^(-n) only by a scalar factor 2^n, which cancels all
-- normalized moments.
def flavorWeight(n:ℕ)(a x:ℝ):ℝ:=(cosh (a*x/sqrt n))⁻¹^n
theorem flavorWeight_pos(n:ℕ)(a x:ℝ):0<flavorWeight n a x:=by unfold flavorWeight;positivity
theorem flavorWeight_le(n:ℕ)(a x:ℝ):flavorWeight n a x≤1:=by
  unfold flavorWeight
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_cosh _))

theorem flavor_point(a x:ℝ):
    Tendsto (fun n:ℕ↦flavorWeight n a x) atTop (𝓝 (exp (-(a*x)^2/2))):=by
  by_cases E:a*x=0
  · unfold flavorWeight
    simp [E]
  · have P:0 < |a*x|:=abs_pos.mpr E
    let z:=fun n:ℕ↦|a*x|/sqrt n
    have T:Tendsto z atTop (𝓝[>] 0):=by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      · filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
        exact div_pos P (sqrt_pos.mpr (by exact_mod_cast N))
    have H:=(log_cosh_slope.comp T).const_mul ((a*x)^2)
    have A:Tendsto (fun n:ℕ↦(n:ℝ)*log (cosh (a*x/sqrt n))) atTop (𝓝 ((a*x)^2/2)):=by
      rw [mul_one_div] at H
      apply H.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
      try simp only [Function.comp_apply]
      dsimp only [z]
      have R:0<sqrt (n:ℝ):=sqrt_pos.mpr (by exact_mod_cast N)
      have J:cosh (|a*x|/sqrt n)=cosh (a*x/sqrt n):=by
        rw [show |a*x|/sqrt (n:ℝ)=|a*x/sqrt (n:ℝ)| by rw [abs_div,abs_of_pos R],cosh_abs]
      rw [J]
      field_simp [R.ne',abs_ne_zero.mpr E]
      rw [sq_abs,sq_sqrt (Nat.cast_nonneg n)]
      try ring
    have C:Tendsto (fun n:ℕ↦exp (-((n:ℝ)*log (cosh (a*x/sqrt n))))) atTop (𝓝 (exp (-(a*x)^2/2))):=by
      simpa [Function.comp_def,neg_div] using (continuous_exp.continuousAt.tendsto.comp A.neg)
    apply C.congr'
    filter_upwards with n
    unfold flavorWeight
    rw [exp_neg,show exp ((n:ℝ)*log (cosh (a*x/sqrt n)))=(cosh (a*x/sqrt n))^n by rw [exp_nat_mul,exp_log (cosh_pos _)],inv_pow]
#print axioms log_cosh_slope
#print axioms flavor_point
end AdS5CFT4.Localization.BoundaryMatter
