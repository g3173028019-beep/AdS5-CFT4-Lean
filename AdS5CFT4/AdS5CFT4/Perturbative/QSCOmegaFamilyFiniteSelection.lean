import AdS5CFT4.Perturbative.QSCOmegaFamilyFiniteResidual

/-! Genuine approximation consistency for the full Qω nonlinear
problem: simultaneous increasing original transfer height and
physical Chebyshev count. The residuals are those of actual finite
mixed-Q chains with the measured finite-height integral, not an
assumed nearby exact residual. Compact coefficient envelope and
vanishing residual sequence remain hypotheses. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem BuiltAnalyticTrials.finite_grid_exact_limit {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(F:∀p,T.g p=g)(x:ℕ→E)(height count:ℕ→ℕ)
    (HE:Tendsto height atTop atTop)(CO:Tendsto count atTop atTop)
    (η:ℕ→ℝ)(Eη:Tendsto η atTop (𝓝 0))
    (A:Tendsto (fun n=>B.chargeFinite g (height n) (x n)) atTop (𝓝 0))
    (R:∀n j,‖B.residualFinite g (height n) (x n) (2*g*cutNode (count n) j)‖≤η n):
    ∃p:E,B.familyExact g p:=by
  have A0:Tendsto (fun n=>B.familyChargeResidual g (x n)) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero] at A ⊢
    apply Metric.tendsto_nhds.mpr
    intro ε E0
    have H:=B.chargeFinite_uniform g G
    rw [Metric.tendstoUniformlyOn_iff] at H
    have J:=HE.eventually (H (ε/2) (by positivity))
    have Q:=A.eventually_lt_const (show 0<ε/2 from by positivity)
    filter_upwards [J,Q] with n N L
    have P:=N (x n) (mem_univ _)
    rw [dist_eq_norm] at P
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    calc
      _≤‖B.familyChargeResidual g (x n)-B.chargeFinite g (height n) (x n)‖+
        ‖B.chargeFinite g (height n) (x n)‖:=by
          convert norm_add_le (B.familyChargeResidual g (x n)-B.chargeFinite g (height n) (x n))
            (B.chargeFinite g (height n) (x n)) using 1
          rw [sub_add_cancel]
      _<ε:=by linarith
  have D(t:ℝ)(P:t∈Ioo (-2*g) (2*g)):Tendsto (fun n=>B.familyResidual g (x n) t) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply Metric.tendsto_nhds.mpr
    intro ε E0
    have J:=CO.eventually (B.family_grid_uniform g G (ε/3) (by positivity))
    have H:=B.residualFinite_uniform g G
    rw [Metric.tendstoUniformlyOn_iff] at H
    have L:=HE.eventually (H (ε/3) (by positivity))
    filter_upwards [J,L,Eη.eventually_lt_const (show 0<ε/3 by positivity)] with n N M Q
    obtain ⟨j,A1⟩:=N (x n) t (Ioo_subset_Icc_self P)
    let s:=2*g*cutNode (count n) j
    have P1:=M (x n,s) ⟨mem_univ _,cutNode_physical_mem g G (count n) j⟩
    rw [dist_eq_norm] at P1
    have T0:=R n j
    change ‖B.residualFinite g (height n) (x n) s‖≤η n at T0
    change ‖B.familyResidual g (x n) t-B.familyResidual g (x n) s‖<ε/3 at A1
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    have U:=norm_add_le (B.familyResidual g (x n) t-B.familyResidual g (x n) s)
      (B.familyResidual g (x n) s-B.residualFinite g (height n) (x n) s+B.residualFinite g (height n) (x n) s)
    rw [sub_add_cancel,sub_add_cancel] at U
    have V:=norm_add_le (B.familyResidual g (x n) s-B.residualFinite g (height n) (x n) s)
      (B.residualFinite g (height n) (x n) s)
    rw [sub_add_cancel] at V
    linarith
  obtain ⟨p,B0,B1⟩:=B.familySelection g G x A0 D
  exact ⟨p,(B.familyExact_iff g G F p).mpr ((B.familyObjective_zero g G p).mpr ⟨B0,B1⟩)⟩

#print axioms BuiltAnalyticTrials.finite_grid_exact_limit
end AdS5CFT4.Perturbative.QSC.MixedQ
