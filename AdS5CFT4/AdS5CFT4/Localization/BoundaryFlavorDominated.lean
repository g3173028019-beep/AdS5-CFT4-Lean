import AdS5CFT4.Localization.BoundaryFlavorMovingWeight
/-! All fixed moments of the rescaled literal Weyl hemisphere
weight, with genuine integrability and moving-flavour DCT. -/
noncomputable section
open Real Filter Finset MeasureTheory Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryFlavor
open MassLinear MassRadius
theorem radius_nonneg{N:ℕ}(x:cartan N):0≤R x:=sum_nonneg (fun _ _↦sq_nonneg _)
theorem radius_cap{N:ℕ}(x:cartan N):R x≤N*exp (2*size x):=by
  unfold R
  calc
    _≤∑i:Fin N,exp (2*size x):=by
      apply sum_le_sum
      intro i _
      have H:|x i|≤exp (size x):=(coord_le x i).trans (by linarith [add_one_le_exp (size x)])
      have A:=pow_le_pow_left₀ (abs_nonneg _) H 2
      rwa [sq_abs,←exp_natCast_mul] at A
    _=_:=by simp

def numerator(N:ℕ)(a:ℝ)(q k:ℕ):ℝ:=∫x:cartan N,(R x)^k*weight a q x ∂weylMeasure N
def target(N:ℕ)(a:ℝ)(k:ℕ):ℝ:=∫x:cartan N,(R x)^k*exp (-(a^2)*R x/2) ∂weylMeasure N

theorem weighted_meas (N:ℕ)(a:ℝ)(q k:ℕ):
    Measurable (fun x:cartan N↦(R x)^k*weight a q x):=by
  apply Measurable.mul
  · exact (show Continuous (R (N:=N)) by unfold R;fun_prop).measurable.pow_const _
  · exact weight_meas N a q
theorem weighted_bound {N:ℕ}(a:ℝ){q:ℕ}(Q:0<q)(k:ℕ)(x:cartan N):
    |(R x)^k*weight a q x|≤(N:ℝ)^k*exp ((2*k+2*|a| *N^2)*size x):=by
  rw [abs_mul,abs_pow,abs_of_nonneg (radius_nonneg x)]
  have E :=pow_le_pow_left₀ (radius_nonneg x) (radius_cap x) k
  rw [mul_pow,←exp_natCast_mul] at E
  calc
    _≤((N:ℝ)^k*exp (k*(2*size x)))*exp (2*|a| *(N:ℝ)^2*size x):=
      mul_le_mul E (weight_bound a Q x) (abs_nonneg _) (by positivity)
    _=_:=by rw [mul_assoc,←exp_add];congr 2;ring

theorem numerator_integrable(N:ℕ)(a:ℝ){q:ℕ}(Q:0<q)(k:ℕ):
    Integrable (fun x:cartan N↦(R x)^k*weight a q x) (weylMeasure N):=
  ((size_exp N (2*k+2*|a| *N^2)).const_mul ((N:ℝ)^k)).mono'
    (weighted_meas N a q k).aestronglyMeasurable
    (ae_of_all _ fun x↦by rw [Real.norm_eq_abs];exact weighted_bound a Q k x)

theorem actual_limit(N:ℕ)(a:ℝ)(k:ℕ):
    Tendsto (fun q:ℕ↦numerator N a q k) atTop (𝓝 (target N a k)):=by
  unfold numerator target
  apply tendsto_integral_filter_of_dominated_convergence (fun x:cartan N↦(N:ℝ)^k*exp ((2*k+2*|a| *N^2)*size x))
  · exact .of_forall (fun q↦(weighted_meas N a q k).aestronglyMeasurable)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with q Q
    exact ae_of_all _ (fun x↦by rw [Real.norm_eq_abs];exact weighted_bound a Q k x)
  · exact (size_exp N (2*k+2*|a| *N^2)).const_mul _
  · exact ae_of_all _ (fun x↦(weight_limit a x).const_mul ((R x)^k))
#print axioms numerator_integrable
#print axioms actual_limit
end AdS5CFT4.Localization.BoundaryFlavor
