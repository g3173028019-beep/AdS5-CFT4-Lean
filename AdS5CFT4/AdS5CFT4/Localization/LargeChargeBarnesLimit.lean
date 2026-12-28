import AdS5CFT4.Localization.LargeChargeBarnesFubini
/-! Dominated large-charge limit in the true Fourier-Laplace row:
normalized radial cosine deficit converges pointwise to 1−J₀,
with a quadratic uniform bound at the origin, and the genuine
t³ e^(−nt) envelope is integrable on the whole positive half-line.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open MassKernel JanusGaugeFrame TTStarRadialMeasure
lemma loss_measurable{N:ℕ}(j:ℕ):Measurable (fun c:ℝ↦loss (N:=N) c j):=by
  unfold loss
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry stateDensity charTest
  fun_prop
def limitingRow(m:ℕ)(c:ℝ):ℝ:=
  ∫t,modeWeight (p m) t*(1-besselJ (c*t)) ∂halfLine
lemma loss_weight_meas{N:ℕ}(m:ℕ)(c:ℝ)(j:ℕ):
    Measurable (fun t:ℝ↦modeWeight (p m) t*loss (N:=N) (c*t) j):=
  (by unfold modeWeight;fun_prop : Measurable (modeWeight (p m))).mul
     ((loss_measurable (N:=N) j).comp (by fun_prop))
lemma weighted_bound{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ){j:ℕ}(J:0<j){t:ℝ}(T:0<t):
    ‖modeWeight (p m) t*loss (N:=N) (c*t) j‖ ≤ 
       ((shape N+2)*c^2/2)*weightGamma (p m) t:=by
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg (p_pos m) T) (loss_nonneg N2 _ _))]
  have H:=mul_le_mul_of_nonneg_left (loss_bound N2 (c*t) J) (weight_nonneg (p_pos m) T)
  unfold weightGamma
  convert H using 1 <;> ring
theorem mode_bound{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ){j:ℕ}(J:0<j):
    0 ≤ modeAverage (N:=N) m c j ∧
    modeAverage (N:=N) m c j ≤ 6*(shape N+2)*c^2/(p m)^3:=by
  rw [mode_fubini N2]
  have I:Integrable (fun t:ℝ↦modeWeight (p m) t*loss (N:=N) (c*t) j) halfLine:=by
    apply ((gamma_int (p_pos m)).const_mul ((shape N+2)*c^2/2)).mono' (loss_weight_meas m c j).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
    exact weighted_bound N2 m c J T
  refine ⟨integral_nonneg_of_ae ?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
    exact mul_nonneg (weight_nonneg (p_pos m) T) (loss_nonneg N2 _ _)
  · have D:∀ᵐt:ℝ∂halfLine, modeWeight (p m) t*loss (N:=N) (c*t) j ≤ 
        ((shape N+2)*c^2/2)*weightGamma (p m) t:=by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using weighted_bound N2 m c J T)
    calc _ ≤ ∫t,((shape N+2)*c^2/2)*weightGamma (p m) t ∂halfLine:=
        integral_mono_ae I ((gamma_int (p_pos m)).const_mul _) D
      _=_:=by rw [integral_const_mul,gamma_value (p_pos m)];ring
theorem mode_large_charge{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ):
    Tendsto (modeAverage (N:=N) m c) atTop (𝓝 (limitingRow m c)):=by
  unfold limitingRow
  have H:=tendsto_integral_filter_of_dominated_convergence
    (μ:=halfLine) (l:=(atTop:Filter ℕ))
    (F:=fun j t↦modeWeight (p m) t*loss (N:=N) (c*t) j)
    (f:=fun t↦modeWeight (p m) t*(1-besselJ (c*t)))
    (fun t↦((shape N+2)*c^2/2)*weightGamma (p m) t)
    (Eventually.of_forall (fun j↦(loss_weight_meas m c j).aestronglyMeasurable)) ?_
    ((gamma_int (p_pos m)).const_mul _) ?_
  · apply H.congr
    intro j
    exact (mode_fubini N2 m c j).symm
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with j J
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
    exact weighted_bound N2 m c J T
  · exact Eventually.of_forall (fun t↦(loss_limit N2 (c*t)).const_mul _)
#print axioms mode_bound
#print axioms mode_large_charge
end AdS5CFT4.Localization.LargeChargeRadial
