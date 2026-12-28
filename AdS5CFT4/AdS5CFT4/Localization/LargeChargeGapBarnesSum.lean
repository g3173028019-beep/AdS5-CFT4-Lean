import AdS5CFT4.Localization.LargeChargeGapBarnesLimit
/-! The actual all-mode Barnes kernel under the original fixed-rank
heavy Weyl state: absolute sum/integral exchange and the convergent
heavy-charge limit. -/
noncomputable section
open Real MeasureTheory Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeGap
open MassKernel

def rowDensity{N:ℕ}(m:ℕ)(c:ℝ)(j:ℕ)(x:cartan N):ℝ:=
  density j x*∑i:Fin N,∑k:Fin N,curvature m (arg c j x i k)

theorem row_density_nonneg{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ)(j:ℕ)(x:cartan N):
    0≤rowDensity m c j x:=
  mul_nonneg (density_nonneg N2 j x)
    (sum_nonneg fun _ _↦sum_nonneg fun _ _↦(mode_bounds _ _).1)

theorem row_density_bound{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ)(j:ℕ)(x:cartan N):
    rowDensity m c j x≤(12/(p m)^3)*positiveMoment c j 1 x:=by
  unfold rowDensity positiveMoment
  have H: (∑i:Fin N,∑k:Fin N,curvature m (arg c j x i k)) ≤
      ∑i:Fin N,∑k:Fin N,(12/(p m)^3)*(arg c j x i k)^(2*1)/((2*1).factorial:ℝ):=by
    apply sum_le_sum;intro i _
    apply sum_le_sum;intro k _
    have E:(12/(p m)^3)*(arg c j x i k)^(2*1)/((2*1).factorial:ℝ)=6*(arg c j x i k)^2/(p m)^3:=by norm_num;ring
    rw [E]
    exact (mode_bounds _ _).2.1
  have E: (∑i:Fin N,∑k:Fin N,(12/(p m)^3)*(arg c j x i k)^(2*1)/((2*1).factorial:ℝ)) =
      (12/(p m)^3)*∑i:Fin N,∑k:Fin N,(arg c j x i k)^(2*1)/((2*1).factorial:ℝ):=by
    simp_rw [mul_div_assoc,mul_sum]
  rw [E] at H
  exact (mul_le_mul_of_nonneg_left H (density_nonneg N2 j x)).trans_eq (by ring)

theorem row_density_meas{N:ℕ}(m:ℕ)(c:ℝ)(j:ℕ):Measurable (rowDensity (N:=N) m c j):=by
  unfold rowDensity
  apply Measurable.mul (density_meas j)
  unfold curvature arg
  apply Finset.measurable_sum;intro i _
  apply Finset.measurable_sum;intro k _
  fun_prop

theorem row_density_integrable{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ)(j:ℕ):
    Integrable (rowDensity (N:=N) m c j) (weylMeasure N):=by
  apply ((positive_integrable N2 c j 1).const_mul (12/(p m)^3)).mono' (row_density_meas m c j).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (row_density_nonneg N2 _ _ _ _)]
  exact row_density_bound N2 m c j x

theorem mode_summable(x:ℝ):Summable (fun m:ℕ↦curvature m x):=by
  apply ((sum_moment (s:=3) (by decide)).mul_left (6*x^2)).of_nonneg_of_le
  · intro m;exact (mode_bounds m x).1
  · intro m
    exact (mode_bounds m x).2.1.trans_eq (by ring)

def barnesAverage(N:ℕ)(c:ℝ)(j:ℕ):ℝ:=
  ∫x:cartan N,density j x*∑i:Fin N,∑k:Fin N,kernel (arg c j x i k) ∂weylMeasure N

theorem kernel_pointwise{N:ℕ}(c:ℝ)(j:ℕ)(x:cartan N):
    (∑'m:ℕ,rowDensity m c j x)=density j x*∑i:Fin N,∑k:Fin N,kernel (arg c j x i k):=by
  simp_rw [rowDensity,tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun i _↦summable_sum (fun k _↦mode_summable (arg c j x i k)))]
  apply congrArg (fun a:ℝ↦density j x*a)
  apply sum_congr rfl;intro i _
  rw [Summable.tsum_finsetSum (fun k _↦mode_summable (arg c j x i k))]
  rfl

theorem barnes_sum{N:ℕ}(N2:1<N)(c:ℝ){j:ℕ}(J:0<j):
    barnesAverage N c j=∑'m:ℕ,rowAverage N m c j:=by
  have I(m:ℕ):Integrable (rowDensity (N:=N) m c j) (weylMeasure N):=row_density_integrable N2 m c j
  have D:Summable (fun m:ℕ↦∫x:cartan N,‖rowDensity m c j x‖ ∂weylMeasure N):=by
    have E(m:ℕ)(x:cartan N):‖rowDensity m c j x‖=rowDensity m c j x:=Real.norm_of_nonneg (row_density_nonneg N2 _ _ _ _)
    simp_rw [E]
    change Summable (fun m:ℕ↦rowAverage N m c j)
    apply ((sum_moment (s:=3) (by decide)).mul_left (12*prefactor N c)).of_nonneg_of_le
    · intro m;exact (row_bound N2 m c J).1
    · intro m;exact (row_bound N2 m c J).2.trans_eq (by ring)
  unfold barnesAverage
  simp_rw [←kernel_pointwise]
  rw [←integral_tsum_of_summable_integral_norm I D]
  rfl

def limitingBarnes(N:ℕ)(c:ℝ):ℝ:=∑'m:ℕ,limitRow N m c
theorem barnes_limit{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (barnesAverage N c) atTop (𝓝 (limitingBarnes N c)):=by
  have D:=tendsto_tsum_of_dominated_convergence ((sum_moment (s:=3) (by decide)).mul_left (12*prefactor N c))
    (fun m:ℕ↦row_limit N2 m c)
    (show ∀ᶠj:ℕ in atTop,∀m:ℕ,‖rowAverage N m c j‖≤(12*prefactor N c)*(1/(p m)^3) by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with j J m
      rw [Real.norm_of_nonneg (row_bound N2 m c J).1]
      exact (row_bound N2 m c J).2.trans_eq (by ring))
  apply D.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j J
  exact (barnes_sum N2 c J).symm
#print axioms barnes_sum
#print axioms barnes_limit
end AdS5CFT4.Localization.LargeChargeGap
