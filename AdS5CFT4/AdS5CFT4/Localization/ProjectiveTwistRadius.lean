import AdS5CFT4.Localization.ProjectiveTwistWeak
/-! Independently measured charge-two radial observable of the
twisted crosscap in the genuine fixed-rank weak limit.  In the
Wishart coordinate y=a²/(2σ²) its total tends to n(n+α),
α=−1/2 in symmetric charge conjugation and +1/2 in antisymmetric.
Use actual earlier parity root moments and a true moving-measure
dominated convergence, not a presumed planar/generic Laguerre saddle. -/
noncomputable section
open Real Finset MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.ProjectiveTwist
open ClassicalRootMass MassRadius MassLinear
theorem R_bound {n:ℕ}(x:cartan n):R x≤n*exp (2*size x):=by
  unfold R
  calc
    _≤∑i:Fin n,exp (2*size x):=by
      apply sum_le_sum;intro i _
      have H:|x i| ≤ exp (size x):=(coord_le x i).trans (by linarith [add_one_le_exp (size x)])
      have A:=pow_le_pow_left₀ (abs_nonneg _) H 2
      rwa [sq_abs,←exp_natCast_mul] at A
    _=_:=by simp
theorem R_nonneg {n:ℕ}(x:cartan n):0 ≤ R x:=sum_nonneg (fun _ _↦sq_nonneg _)
def radiusMeasured(n:ℕ)(σ:ℝ)(e:Bool):ℝ:=∫x:cartan n,scaled σ e x*R x ∂rootMeasure n (parity e)
theorem radial_capI(n:ℕ)(e:Bool):Integrable (fun x:cartan n↦n*residual e 0^n*exp ((π+2)*size x))
    (rootMeasure n (parity e)):=(size_exp_root n _ (parity_le e) (π+2)).const_mul _
theorem radial_bound {n:ℕ}{σ:ℝ}(S:0≤σ)(T:σ≤1)(e:Bool)(x:cartan n):
    scaled σ e x*R x≤n*residual e 0^n*exp ((π+2)*size x):=by
  calc
    _≤(residual e 0^n*exp (π*size x))*((n:ℝ)*exp (2*size x)):=
      mul_le_mul (scaled_bound S T e x) (R_bound x) (R_nonneg x) (mul_nonneg (pow_nonneg (residual_pos _ _).le _) (exp_pos _).le)
    _=_:=by rw [add_mul,exp_add];ring
theorem radial_weak_limit(n:ℕ)(e:Bool):
    Tendsto (fun σ:ℝ↦radiusMeasured n σ e) (𝓝[>] (0:ℝ))
      (𝓝 (residual e 0^n*(colorDim n (parity e)*rootPartition n (parity e)))):=by
  have L:Tendsto (fun σ:ℝ↦radiusMeasured n σ e) (𝓝[>] (0:ℝ))
    (𝓝 (radiusMeasured n 0 e)):=by
    unfold radiusMeasured
    have C:Continuous (R (N:=n)):=by unfold R;fun_prop
    apply tendsto_integral_filter_of_dominated_convergence (fun x↦n*residual e 0^n*exp ((π+2)*size x))
      (Eventually.of_forall (fun σ↦((scaled_contX σ e).mul C).aestronglyMeasurable)) _ (radial_capI n e)
    · exact ae_of_all _ (fun x↦((scaled_contσ e x).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with σ S T
      apply ae_of_all;intro x
      change ‖scaled σ e x*R x‖≤_
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (scaled_nonneg σ e x) (R_nonneg x))]
      exact radial_bound (le_of_lt S) T.le e x
  have E:radiusMeasured n 0 e=residual e 0^n*(colorDim n (parity e)*rootPartition n (parity e)):=by
    unfold radiusMeasured
    simp_rw [scaled_zero,integral_const_mul]
    have Q:=radial_measured n (parity e) 1
    simp only [pow_one,step,mul_one] at Q
    rw [Q]
  rwa [E] at L
theorem weak_normalized_radius(n:ℕ)(e:Bool):
    Tendsto (fun σ:ℝ↦radiusMeasured n σ e/(2*measured n σ e)) (𝓝[>] (0:ℝ))
      (𝓝 ((n:ℝ)*(n+(if e then 1/2 else -1/2)))):=by
  have P:=weak_coeff_pos n e
  have L:2*(residual e 0^n*rootPartition n (parity e))≠0:=mul_ne_zero (by norm_num) P.ne'
  have H:=(radial_weak_limit n e).div ((weak_limit n e).const_mul (2:ℝ)) L
  convert H using 2
  unfold colorDim
  field_simp [(residual_pos e 0).ne',(part_pos n _ (parity_le e)).ne']
  cases e <;> simp [parity] <;> ring
#print axioms weak_normalized_radius
end AdS5CFT4.Localization.ProjectiveTwist
