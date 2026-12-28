import AdS5CFT4.Localization.LargeChargeBarnesLimit
/-! All perturbative Barnes product modes at fixed gauge rank and
large maximal-trace depth. The original sum of curvature modes
and true Gaussian integral commute under the uniform n⁻³ bound;
then the large-charge limit commutes with that infinite sum.
This concerns the zero-instanton localized Hessian insertion.
-/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open MassKernel JanusGaugeFrame TTStarRadialMeasure
def barnesAverage{N:ℕ}(c:ℝ)(j:ℕ):ℝ:=
  ∫u:SU N,stateDensity j u*kernel (radialArg c j u)
lemma radialArg_sq{N:ℕ}(c:ℝ)(j:ℕ)(u:SU N):
    radialArg c j u^2=c^2*(((j:ℝ)⁻¹)*‖u‖^2):=by
  unfold radialArg;rw [mul_pow,sq_sqrt (by positivity)]
lemma raw_mode_int{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ)(j:ℕ):
    Integrable (fun u:SU N↦stateDensity j u*curvature m (radialArg c j u)):=by
  apply ((first_int N2 j).const_mul (6*c^2/(p m)^3)).mono'
  · have C:Continuous (curvature m):=by unfold curvature;fun_prop (disch:=intro;positivity [p_pos m])
    have B:Continuous (stateDensity (N:=N) j):=by unfold stateDensity;fun_prop (disch:=intro;positivity [normalizer_pos N2 j])
    have A:Continuous (radialArg (N:=N) c j):=by unfold radialArg;fun_prop
    exact (B.mul (C.comp A)).aestronglyMeasurable
  · exact Eventually.of_forall (fun u↦by
      rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg N2 j u) (mode_bounds m (radialArg c j u)).1)]
      have H:=mul_le_mul_of_nonneg_left (mode_bounds m (radialArg c j u)).2.1 (density_nonneg N2 j u)
      rw [radialArg_sq] at H
      convert H using 1 <;> ring)
lemma mode_sum_bound{N:ℕ}(N2:1<N)(c:ℝ):
    Summable (fun m↦6*(shape N+2)*c^2/(p m)^3):=by
  have S:Summable (fun m:ℕ↦1/(p m)^3):=sum_moment (by decide:1<3)
  have T:=S.mul_left (6*(shape N+2)*c^2)
  simpa only [mul_one_div] using T
theorem actual_barnes_series{N:ℕ}(N2:1<N)(c:ℝ){j:ℕ}(J:0<j):
    barnesAverage (N:=N) c j=∑'m,modeAverage (N:=N) m c j:=by
  have H:Summable (fun m↦∫u:SU N,‖stateDensity j u*curvature m (radialArg c j u)‖):=by
    simp_rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg N2 j _) (mode_bounds _ _).1)]
    change Summable (fun m↦modeAverage (N:=N) m c j)
    exact (mode_sum_bound N2 c).of_nonneg_of_le (fun m↦(mode_bound N2 m c J).1)
      (fun m↦(mode_bound N2 m c J).2)
  unfold barnesAverage kernel
  simp_rw [←tsum_mul_left]
  rw [←integral_tsum_of_summable_integral_norm (fun m↦raw_mode_int N2 m c j) H]
  rfl
theorem actual_barnes_limit{N:ℕ}(N2:1<N)(c:ℝ):
    Tendsto (barnesAverage (N:=N) c) atTop (𝓝 (∑'m,limitingRow m c)):=by
  have H:=tendsto_tsum_of_dominated_convergence (mode_sum_bound N2 c)
    (fun m↦mode_large_charge N2 m c)
    (show ∀ᶠj:ℕ in atTop,∀m:ℕ,‖modeAverage (N:=N) m c j‖ ≤ 6*(shape N+2)*c^2/(p m)^3 by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with j J m
      have B:=mode_bound N2 m c J
      simpa only [Real.norm_of_nonneg B.1] using B.2)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j J
  exact (actual_barnes_series N2 c J).symm
#print axioms actual_barnes_series
#print axioms actual_barnes_limit
end AdS5CFT4.Localization.LargeChargeRadial
