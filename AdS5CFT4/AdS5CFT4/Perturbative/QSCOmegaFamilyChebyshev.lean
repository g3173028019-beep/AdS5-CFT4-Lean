import AdS5CFT4.Perturbative.QSCOmegaFamilyPhysicalExact
import AdS5CFT4.Perturbative.QSCChebyshevSampling

/-! The genuine full Qω residual uses a moving Chebyshev grid.
Joint closed-cut continuity on the same compact family proves
uniform control between successive nodes. An arbitrarily small
maximum error on growing actual cut grids, together with the
asymptotic charges, suffices for exact physical selection. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem cutNode_physical_mem(g:ℝ)(G:0<g)(n:ℕ)(j:Fin (n+1)):
    2*g*cutNode n j∈Icc (-2*g) (2*g):=by
  have P:=cutNode_mem n j
  constructor <;>nlinarith [G,P.1,P.2]

theorem cutNode_physical_near(g:ℝ)(G:0<g)(n:ℕ)(t:ℝ)(P:t∈Icc (-2*g) (2*g)):
    ∃j:Fin (n+1),|2*g*cutNode n j-t|≤2*g*Real.pi/((n:ℝ)+1):=by
  have A:0<2*g:=by positivity
  have S:t/(2*g)∈Icc (-1:ℝ) 1:=by
    constructor
    · exact (le_div_iff₀ A).mpr (by linarith [P.1])
    · exact (div_le_iff₀ A).mpr (by linarith [P.2])
  obtain ⟨j,J⟩:=cutNode_near n _ S
  refine ⟨j,?_⟩
  have R:2*g*(cutNode n j-t/(2*g))=2*g*cutNode n j-t:=by field_simp [A.ne']
  rw [←R,abs_mul,abs_of_pos A]
  exact (mul_le_mul_of_nonneg_left J A.le).trans_eq (by ring)

theorem BuiltAnalyticTrials.family_grid_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(ε:ℝ)(E0:0<ε):
    ∀ᶠn:ℕ in atTop,∀p:E,∀t∈Icc (-2*g) (2*g),
      ∃j:Fin (n+1),‖B.familyResidual g p t-B.familyResidual g p (2*g*cutNode n j)‖<ε:=by
  let K:Set (E × ℝ):=univ ×ˢ Icc (-2*g) (2*g)
  have C:IsCompact K:=isCompact_univ.prod isCompact_Icc
  have U:=C.uniformContinuousOn_of_continuous (B.familyResidual_joint g G)
  rw [Metric.uniformContinuousOn_iff] at U
  obtain ⟨δ,D,H⟩:=U ε E0
  have A:Tendsto (fun n:ℕ=>2*g*Real.pi/((n:ℝ)+1)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (2*g*Real.pi)
  filter_upwards [A.eventually_lt_const D] with n N
  intro p t P
  obtain ⟨j,J⟩:=cutNode_physical_near g G n t P
  refine ⟨j,?_⟩
  have Q:(p,t)∈K:=⟨mem_univ _,P⟩
  have R:(p,2*g*cutNode n j)∈K:=⟨mem_univ _,cutNode_physical_mem g G n j⟩
  have L:dist (p,t) (p,2*g*cutNode n j)<δ:=by
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff]
    exact ⟨D,(by rw [abs_sub_comm];exact J.trans_lt N)⟩
  simpa only [dist_eq_norm] using H (p,t) Q (p,2*g*cutNode n j) R L

theorem BuiltAnalyticTrials.family_grid_limit {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(F:∀p,T.g p=g)(x:ℕ→E)(count:ℕ→ℕ)(C:Tendsto count atTop atTop)
    (η:ℕ→ℝ)(Hη:Tendsto η atTop (𝓝 0))
    (A:Tendsto (fun n=>B.familyChargeResidual g (x n)) atTop (𝓝 0))
    (H:∀n j,‖B.familyResidual g (x n) (2*g*cutNode (count n) j)‖≤η n):
    ∃p:E,B.familyExact g p:=by
  have D(t:ℝ)(P:t∈Ioo (-2*g) (2*g)):
      Tendsto (fun n=>B.familyResidual g (x n) t) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply Metric.tendsto_nhds.mpr
    intro ε ε0
    have J:=C.eventually (B.family_grid_uniform g G (ε/2) (by positivity))
    filter_upwards [J,Hη.eventually_lt_const (show 0<ε/2 by positivity)] with n N M
    obtain ⟨j,L⟩:=N (x n) t (Ioo_subset_Icc_self P)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    calc
      _≤‖B.familyResidual g (x n) t-B.familyResidual g (x n) (2*g*cutNode (count n) j)‖+
        ‖B.familyResidual g (x n) (2*g*cutNode (count n) j)‖:=by
          convert norm_add_le (B.familyResidual g (x n) t-B.familyResidual g (x n) (2*g*cutNode (count n) j))
            (B.familyResidual g (x n) (2*g*cutNode (count n) j)) using 1
          rw [sub_add_cancel]
      _<ε:=by linarith [H n j]
  obtain ⟨p,B0,B1⟩:=B.familySelection g G x A D
  exact ⟨p,(B.familyExact_iff g G F p).mpr ((B.familyObjective_zero g G p).mpr ⟨B0,B1⟩)⟩

#print axioms BuiltAnalyticTrials.family_grid_uniform
#print axioms BuiltAnalyticTrials.family_grid_limit
end AdS5CFT4.Perturbative.QSC.MixedQ
