import AdS5CFT4.Perturbative.BESCuspHilbertContinuity
/-! Actual parameter continuity of the finite-g BES Bessel kernels
and the original doubled dressing integral; local uniform global
kernel bounds give true thermal Hilbert strong continuity and the
continuity of its actual inhomogeneous source. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false
theorem K0_param(t s:ℝ):Continuous (fun g=>K0 g t s):=by
  unfold K0
  have A:Continuous (fun p:ℝ×ℝ=>p.2*bessel0 (p.1*p.2*t)*bessel0 (p.1*p.2*s)):=
    (continuous_snd.mul (continuous_bessel0.comp (by fun_prop))).mul (continuous_bessel0.comp (by fun_prop))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' A _ _
theorem K1_param(t s:ℝ):Continuous (fun g=>K1 g t s):=by
  unfold K1
  have A:Continuous (fun p:ℝ×ℝ=>p.2*bessel1 (p.1*p.2*t)*bessel1 (p.1*p.2*s)):=
    (continuous_snd.mul (continuous_bessel1.comp (by fun_prop))).mul (continuous_bessel1.comp (by fun_prop))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' A _ _
theorem Kd_param(t s:ℝ):Continuous (fun g=>Kd g t s):=by
  unfold Kd
  apply (show Continuous (fun g:ℝ=>8*g^2) by fun_prop).mul
  apply MeasureTheory.continuous_of_dominated (bound:=fun r=>1/4*z r)
  · intro g
    exact ((z_meas.aestronglyMeasurable).mul (((K1_right_cont g t).mul (K0_left_cont g s)).aestronglyMeasurable))
  · intro g
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r R
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos R),abs_mul]
    have A:|K1 g t r| * |K0 g r s|≤1/4:=(mul_le_mul (K1_bound _ _ _) (K0_bound _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_left A (z_pos R)).trans_eq (by ring)
  · exact z_L1.const_mul _
  · apply ae_of_all _
    intro r
    exact continuous_const.mul ((K1_param t r).mul (K0_param r s))
theorem Kfull_param(t s:ℝ):Continuous (fun g=>Kfull g t s):=
  ((K0_param t s).add (K1_param t s)).add (Kd_param t s)
def localCap(g:ℝ):ℝ:=major (|g|+1)
theorem localCap_nonneg(g:ℝ):0≤localCap g:=by unfold localCap major;positivity [(moment_pos 1 (by decide)).le]
theorem localCap_bound(g a:ℝ)(A:|a|≤|g|+1):(fullKernel a).cap≤localCap g:=by
  change major a≤major (|g|+1)
  unfold major
  have P:a^2≤(|g|+1)^2:=by rw [←sq_abs a];exact pow_le_pow_left₀ (abs_nonneg _) A _
  nlinarith [mul_le_mul_of_nonneg_right P (moment_pos 1 (by decide)).le]
theorem localCap_eventually(g:ℝ):∀ᶠ a in 𝓝 g,(fullKernel a).cap≤localCap g:=by
  have T:=continuous_abs.continuousAt (x:=g)
  have A:∀ᶠ a:ℝ in 𝓝 g,|a| < |g|+1:=T.tendsto.eventually_lt_const (by linarith)
  filter_upwards [A] with a E
  exact localCap_bound g a E.le
theorem full_hilbert_param(g:ℝ)(f:H):
    Tendsto (fun a=>HOp (fullKernel a) f) (𝓝 g) (𝓝 (HOp (fullKernel g) f)):=by
  apply HOp_param fullKernel g (localCap g) f (localCap_nonneg g)
    (fun t s=>(Kfull_param t s).continuousAt.tendsto) (localCap_eventually g)
  exact localCap_bound g g (by linarith)
theorem forcing_param(g:ℝ):
    Tendsto weightedForcing (𝓝 g) (𝓝 (weightedForcing g)):=by
  apply reps_tendsto weightedForcing (fun a t=>Kfull a t 0) g (localCap g) (localCap_nonneg g)
  · intro a
    exact BoundedContinuousFunction.coeFn_toLp _ _ _ _
  · intro a
    exact potential_cont (fullKernel a)
  · intro t
    exact (Kfull_param t 0).continuousAt.tendsto
  · filter_upwards [localCap_eventually g] with a E t
    exact (Kfull_bound a t 0).trans E
  · intro t
    exact (Kfull_bound g t 0).trans (localCap_bound g g (by linarith))
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.full_hilbert_param
#print axioms AdS5CFT4.Perturbative.BES.Cusp.forcing_param
