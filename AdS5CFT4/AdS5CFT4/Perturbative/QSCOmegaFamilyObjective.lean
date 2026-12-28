import AdS5CFT4.Perturbative.QSCOmegaFamilyJointResidual

/-! Actual measured nonnegative full Qω objective. The only
remaining variables are the analytic Laurent data and dimension,
the normalized physical mixed Q and phase modes having already
been constructed. On a compact genuine analytic family the
objective achieves a minimum. Zero is equivalent to the whole-cut
equations, not just a vanishing discrete residual. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.familyCutLoss {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(p:E):ℝ:=
  ∫t,‖B.familyResidual g p t‖^2 ∂cutMeasure (-2*g) (2*g)

def BuiltAnalyticTrials.familyObjective {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(p:E):ℝ:=
  ‖B.familyChargeResidual g p‖^2+B.familyCutLoss g p

theorem BuiltAnalyticTrials.familyCutLoss_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g):Continuous (B.familyCutLoss g):=
  compact_cut_family_integral_cont (-2*g) (2*g) (fun p t=>‖B.familyResidual g p t‖^2)
    ((B.familyResidual_joint g G).norm.pow 2)

theorem BuiltAnalyticTrials.familyObjective_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g):Continuous (B.familyObjective g):=
  ((B.familyChargeResidual_cont g G).norm.pow 2).add (B.familyCutLoss_cont g G)

theorem BuiltAnalyticTrials.familyCutLoss_nonneg {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(p:E):
    0≤B.familyCutLoss g p:=integral_nonneg (fun t=>sq_nonneg _)

theorem BuiltAnalyticTrials.familyObjective_nonneg {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(p:E):
    0≤B.familyObjective g p:=add_nonneg (sq_nonneg _) (B.familyCutLoss_nonneg g p)

theorem BuiltAnalyticTrials.familyCutLoss_zero {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(p:E):
    B.familyCutLoss g p=0↔∀t∈Ioo (-2*g) (2*g),B.familyResidual g p t=0:=by
  have C:ContinuousOn (B.familyResidual g p) (Icc (-2*g) (2*g)):=
    compact_cut_family_fiber_cont (-2*g) (2*g) (B.familyResidual g) (B.familyResidual_joint g G) p
  have D:Integrable (fun t=>‖B.familyResidual g p t‖^2) (cutMeasure (-2*g) (2*g)):=
    (C.norm.pow 2).integrableOn_compact isCompact_Icc
  unfold BuiltAnalyticTrials.familyCutLoss
  rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun _=>sq_nonneg _)) D]
  constructor
  · intro Z
    have H:(B.familyResidual g p)=ᵐ[cutMeasure (-2*g) (2*g)] (fun _=>0):=by
      filter_upwards [Z] with t P
      change ‖B.familyResidual g p t‖^2=0 at P
      exact norm_eq_zero.mp (show ‖B.familyResidual g p t‖=0 by nlinarith [P])
    change (B.familyResidual g p)=ᵐ[volume.restrict (Icc (-2*g) (2*g))] (fun _=>0) at H
    rw [←restrict_Ioo_eq_restrict_Icc] at H
    exact Measure.eqOn_open_of_ae_eq H isOpen_Ioo (C.mono Ioo_subset_Icc_self) continuousOn_const
  · intro Z
    change (fun t=>‖B.familyResidual g p t‖^2)=ᵐ[volume.restrict (Icc (-2*g) (2*g))] 0
    rw [←restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (-2*g) (2*g)) measurableSet_Ioo] with t P
    simp [Z t P]

theorem BuiltAnalyticTrials.familyObjective_zero {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(p:E):
    B.familyObjective g p=0↔
      B.familyChargeResidual g p=0∧∀t∈Ioo (-2*g) (2*g),B.familyResidual g p t=0:=by
  unfold BuiltAnalyticTrials.familyObjective
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (B.familyCutLoss_nonneg g p),
    B.familyCutLoss_zero g G p]
  constructor
  · rintro ⟨H,J⟩
    exact ⟨norm_eq_zero.mp ((show ‖B.familyChargeResidual g p‖=0 by nlinarith [H])),J⟩
  · rintro ⟨H,J⟩
    exact ⟨by rw [H,norm_zero];norm_num,J⟩

theorem BuiltAnalyticTrials.familyObjective_min {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)[Nonempty E]:
    ∃p:E,∀q:E,B.familyObjective g p≤B.familyObjective g q:=by
  obtain ⟨p,_,H⟩:=(isCompact_univ : IsCompact (univ:Set E)).exists_isMinOn
    univ_nonempty (B.familyObjective_cont g G).continuousOn
  exact ⟨p,fun q=>H (mem_univ q)⟩

theorem BuiltAnalyticTrials.familyObjective_approach_zero {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(A:∀ε:ℝ,0<ε→∃p:E,B.familyObjective g p<ε):
    ∃p:E,B.familyChargeResidual g p=0∧∀t∈Ioo (-2*g) (2*g),B.familyResidual g p t=0:=by
  obtain ⟨x,_⟩:=A 1 (by norm_num)
  letI:Nonempty E:=⟨x⟩
  obtain ⟨p,P⟩:=B.familyObjective_min g G
  have Z:B.familyObjective g p=0:=by
    apply le_antisymm _ (B.familyObjective_nonneg g p)
    by_contra! H
    obtain ⟨q,Q⟩:=A (B.familyObjective g p) H
    exact not_lt_of_ge (P q) Q
  exact ⟨p,(B.familyObjective_zero g G p).mp Z⟩

#print axioms BuiltAnalyticTrials.familyCutLoss_zero
#print axioms BuiltAnalyticTrials.familyObjective_min
#print axioms BuiltAnalyticTrials.familyObjective_approach_zero
end AdS5CFT4.Perturbative.QSC.MixedQ
