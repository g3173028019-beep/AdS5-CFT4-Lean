import AdS5CFT4.Localization.OrientifoldWilsonPlanar
/-! Actual rescaled parity correction; fresh DCT kernel check pending (bounded elaboration timeout). -/
noncomputable section
open Real Filter Set Finset MeasureTheory
open scoped Topology Interval
namespace AdS5CFT4.Localization.OrientifoldWilsonPlanar
open OrientifoldWilson OrientifoldWilsonCrosscap
set_option maxHeartbeats 600000 in
theorem true_integrated_limit{u:ℝ}(U:0 ≤ u):
    Tendsto (fun n:ℕ↦∫v in (0:ℝ)..u,scaledU n v) atTop (𝓝 (∫v in (0:ℝ)..u,besselRatio v)):=by
  have H:=intervalIntegral.tendsto_integral_filter_of_dominated_convergence (a:=0) (b:=u) (μ:=volume)
    (F:=scaledU) (f:=besselRatio) (bound:=fun _↦exp (3*u/2))
    (Eventually.of_forall (fun n↦by unfold scaledU unitaryLoop orb lagPos;fun_prop))
    ((eventually_gt_atTop (0:ℕ)).mono fun n N↦Eventually.of_forall fun v V↦by
      rw [uIoc_of_le U] at V
      have V0:0 ≤ v:=V.1.le
      have V1:v ≤ u:=V.2
      have X:0 ≤ v/(2*n:ℝ):=by positivity
      unfold scaledU
      rw [Real.norm_eq_abs,abs_of_nonneg (unitary_positive (by omega:0<2*n) X)]
      have B:=uniform_bound (n:=2*n) (by omega) V0
      exact B.trans (exp_le_exp.mpr (by linarith)))
    intervalIntegrable_const
    (Eventually.of_forall fun v V↦by rw [uIoc_of_le U] at V;exact limit_scaledU v V.1.le)
  exact H

theorem physical_scaled_difference{n:ℕ}(N:0<n){u:ℝ}(U:0 ≤ u):
    (2*n:ℝ)*(symplectic n (sqrt (u/(2*n)))-evenSO n (sqrt (u/(2*n))))=
      ∫v in (0:ℝ)..u,scaledU n v:=by
  have N0:(2*n:ℝ)≠0:=by positivity
  have G:0 ≤ u/(2*n:ℝ):=by positivity
  rw [Sp_measured N G,SO_measured N G,genuine_crosscap_integral N]
  unfold scaledU
  have H:=intervalIntegral.integral_comp_div (unitaryLoop (2*n)) N0 (a:=0) (b:=u)
  simpa [smul_eq_mul] using H.symm
theorem actual_first_difference(u:ℝ)(U:0 ≤ u):
    Tendsto (fun n:ℕ↦(2*n:ℝ)*(symplectic n (sqrt (u/(2*n)))-evenSO n (sqrt (u/(2*n)))))
      atTop (𝓝 (∫v in (0:ℝ)..u,besselRatio v)):=by
  apply (true_integrated_limit U).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
  exact (physical_scaled_difference N U).symm

#print axioms actual_first_difference
end AdS5CFT4.Localization.OrientifoldWilsonPlanar
