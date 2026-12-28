import AdS5CFT4.Localization.LargeChargeGapBarnesRow
/-! Dominated large-charge limit of the actual Barnes Schwinger row
at each fixed finite N, and a uniform n^-3 row bound. -/
noncomputable section
open Real Finset MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeGap
open MassKernel TTStarRadialMeasure LargeChargeRadial

def limitRow(N m:ℕ)(c:ℝ):ℝ:=∫t:ℝ,modeWeight (p m) t*limitingLoss N (c*t) ∂halfLine
def prefactor(N:ℕ)(c:ℝ):ℝ:=(N:ℝ)*(shape N+2)*c^2

theorem prefactor_nonneg{N:ℕ}(N2:1<N)(c:ℝ):0≤prefactor N c:=by
  unfold prefactor
  positivity [shape_positive N2]

theorem weighted_meas(N m:ℕ)(c:ℝ)(j:ℕ):
    Measurable (fun t:ℝ↦modeWeight (p m) t*loss N (c*t) j):=
  (by unfold modeWeight;fun_prop : Measurable (modeWeight (p m))).mul
    ((loss_meas N j).comp (by fun_prop))

theorem weighted_bound{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ){j:ℕ}(J:0<j){t:ℝ}(T:0<t):
    ‖modeWeight (p m) t*loss N (c*t) j‖≤prefactor N c*gammaWeight (p m) t:=by
  have P:=loss_bound N2 (c*t) J
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg (p_pos m) T) P.1)]
  have H:=mul_le_mul_of_nonneg_left P.2 (weight_nonneg (p_pos m) T)
  unfold prefactor gammaWeight
  convert H using 1 <;>ring

theorem row_bound{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ){j:ℕ}(J:0<j):
    0≤rowAverage N m c j∧rowAverage N m c j≤12*prefactor N c/(p m)^3:=by
  rw [row_fubini N2]
  have I:Integrable (fun t:ℝ↦modeWeight (p m) t*loss N (c*t) j) halfLine:=by
    apply ((gamma_integrable (p_pos m)).const_mul (prefactor N c)).mono' (weighted_meas N m c j).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
    exact weighted_bound N2 m c J T
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
    exact mul_nonneg (weight_nonneg (p_pos m) T) (loss_bound N2 _ J).1
  · calc _≤∫t:ℝ,prefactor N c*gammaWeight (p m) t ∂halfLine:=by
          apply integral_mono_ae I ((gamma_integrable (p_pos m)).const_mul _)
          filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
          exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using weighted_bound N2 m c J T)
         _=_:=by rw [integral_const_mul,gamma_integral (p_pos m)];ring

theorem row_limit{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ):
    Tendsto (rowAverage N m c) atTop (𝓝 (limitRow N m c)):=by
  unfold limitRow
  have H:=tendsto_integral_filter_of_dominated_convergence
    (μ:=halfLine) (l:=(atTop:Filter ℕ))
    (F:=fun j t↦modeWeight (p m) t*loss N (c*t) j)
    (f:=fun t↦modeWeight (p m) t*limitingLoss N (c*t))
    (fun t↦prefactor N c*gammaWeight (p m) t)
    (Eventually.of_forall (fun j↦(weighted_meas N m c j).aestronglyMeasurable)) ?_
    ((gamma_integrable (p_pos m)).const_mul _) ?_
  · apply H.congr
    intro j
    exact (row_fubini N2 m c j).symm
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with j J
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
    exact weighted_bound N2 m c J T
  · exact Eventually.of_forall (fun t↦(loss_limit N2 (c*t)).const_mul _)
#print axioms row_limit
end AdS5CFT4.Localization.LargeChargeGap
