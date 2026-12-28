import AdS5CFT4.Localization.MassWilsonHessian
import AdS5CFT4.Localization.MassPerturbation
/-! # The actual mixed mass response at small Barnes scale
Fix the line observable rather than sending it to the identity along
with the coupling. The entire Weyl domain is controlled by its real
exponential envelope. The divided curvature limit can therefore be
inserted in the original Gaussian integral, including near collisions.
-/
noncomputable section
open MeasureTheory Real Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson
open MassKernel MassAction MassPairs MassLinear MassHessian

theorem pair_nonnegative{N:ℕ}(x:cartan N):0≤pair 2 x:=by unfold pair;positivity

theorem pair_bound{N:ℕ}(x:cartan N):pair 2 x≤(N:ℝ)^2*exp (4*size x):=by
  unfold pair
  calc
    _≤∑_i:Fin N,∑_j:Fin N,exp (4*size x):=by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have A : |x i-x j|≤2*size x:=(abs_sub _ _).trans (by linarith [coord_le x i,coord_le x j])
      have B:2*size x≤exp (2*size x):=by linarith [add_one_le_exp (2*size x)]
      have H := pow_le_pow_left₀ (abs_nonneg (x i-x j)) (A.trans B) 2
      rw [sq_abs,←exp_natCast_mul] at H
      convert H using 1
      congr 1
      ring
    _=_:=by simp;ring

theorem weighted_pair_integrable{N:ℕ}(W:Test N):
    Integrable (fun x↦W.w x*pair 2 x) (weylMeasure N):=by
  have C:0≤W.cap:=by
    have H:0<W.cap*exp (W.slope*size (0:cartan N)):=(W.positive _).trans_le (W.bound _)
    exact (pos_of_mul_pos_left H (exp_pos _).le).le
  apply ((size_exp N (W.slope+4)).const_mul (W.cap*(N:ℝ)^2)).mono'
  · exact (W.measurable.mul (by unfold pair;fun_prop)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (W.positive x).le (pair_nonnegative x))]
    calc
      _≤(W.cap*exp (W.slope*size x))*((N:ℝ)^2*exp (4*size x)):=
        mul_le_mul (W.bound x) (pair_bound x) (pair_nonnegative x) (by positivity)
      _=_:=by rw [add_mul,exp_add];ring

theorem curvature_scaled_point{N:ℕ}(x:cartan N):
    Tendsto (fun s:ℝ↦insert s x/s^2) (𝓝[≠] 0) (𝓝 (6*moment 3*pair 2 x)):=by
  have F:Tendsto (fun s:ℝ↦6*moment 3*pair 2 x-10*s^2*moment 5*pair 4 x)
      (𝓝[≠] 0) (𝓝 (6*moment 3*pair 2 x)):=by
    have H:Continuous (fun s:ℝ↦6*moment 3*pair 2 x-10*s^2*moment 5*pair 4 x):=by fun_prop
    simpa using (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' F tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    apply (le_div_iff₀ (sq_pos_of_ne_zero hs)).2
    linarith only [(MassPerturbation.point_bounds x s).1]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    apply (div_le_iff₀ (sq_pos_of_ne_zero hs)).2
    linarith only [(MassPerturbation.point_bounds x s).2.1]

theorem insert_nonnegative{N:ℕ}(s:ℝ)(x:cartan N):0 ≤ MassAction.insert s x:=by
  exact sum_nonneg (fun i _↦sum_nonneg (fun j _↦(bounds (gap s x i j)).1))

theorem actual_weighted_limit{N:ℕ}(W:Test N):
    Tendsto (fun s:ℝ↦(∫x,W.w x*insert s x ∂weylMeasure N)/s^2)
      (𝓝[≠] 0) (𝓝 (6*moment 3*(∫x,W.w x*pair 2 x ∂weylMeasure N))):=by
  have M:0≤moment 3:=tsum_nonneg (fun j↦by unfold p;positivity)
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=weylMeasure N) (l:=(𝓝[≠] (0:ℝ)))
    (F:=fun s:ℝ↦fun x:cartan N↦W.w x*(insert s x/s^2))
    (f:=fun x↦W.w x*(6*moment 3*pair 2 x))
    (fun x↦6*moment 3*(W.w x*pair 2 x)) ?_ ?_ ((weighted_pair_integrable W).const_mul _) ?_
  · have A:(fun s:ℝ↦∫x,W.w x*(insert s x/s^2) ∂weylMeasure N)=
      fun s↦(∫x,W.w x*insert s x ∂weylMeasure N)/s^2:=by
      funext s
      simp_rw [←mul_div_assoc]
      rw [integral_div]
    have B:(∫x,W.w x*(6*moment 3*pair 2 x) ∂weylMeasure N)=
      6*moment 3*(∫x,W.w x*pair 2 x ∂weylMeasure N):=by
      simp_rw [show ∀x:cartan N,W.w x*(6*moment 3*pair 2 x)=6*moment 3*(W.w x*pair 2 x) by intro;ring,integral_const_mul]
    rwa [A,B] at H
  · apply Eventually.of_forall
    intro s
    have I:Measurable (insert (N:=N) s):=by unfold MassAction.insert gap;fun_prop
    exact (W.measurable.mul (I.div_const _)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Eventually.of_forall (fun x↦by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (W.positive x).le
        (div_nonneg (insert_nonnegative s x) (sq_nonneg s)))]
      calc
        _≤W.w x*(6*moment 3*pair 2 x):=mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (sq_pos_of_ne_zero hs)).2 (by linarith only [(MassPerturbation.point_bounds x s).2.1]))
          (W.positive x).le
        _=_:=by ring)
  · exact Eventually.of_forall (fun x↦(curvature_scaled_point x).const_mul (W.w x))

#print axioms actual_weighted_limit
end AdS5CFT4.Localization.MassWilson
