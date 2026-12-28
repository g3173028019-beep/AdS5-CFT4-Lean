import AdS5CFT4.Gauge.RNScalarCompact
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-! The compact negative-direction profile is genuinely C¹,
including both interfaces. The chosen polynomial has vanishing
value AND derivative, so zero extension does not hide either a
delta term or a cusp at the support boundaries. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Set Filter MeasureTheory
open scoped Topology
def compactSlope (H ε T:ℝ):ℝ→ℝ:=(Icc (lo H ε T) (hi H ε T)).piecewise (trialCoreD H ε T) (fun _=>0)
theorem slope_cont {H ε T:ℝ} (ep:0<ε) (Tp:0<T):Continuous (compactSlope H ε T):=by
  unfold compactSlope
  apply continuous_piecewise
  · intro u hu
    rw [frontier_Icc (support_order ep Tp).le] at hu
    rcases hu with h|h
    · rw [h];exact (zero_endpoint ep Tp).2.2.1
    · have E:u=hi H ε T:=h
      rw [E];exact (zero_endpoint ep Tp).2.2.2
  · rw [isClosed_Icc.closure_eq]
    exact (core_continuous (H:=H) (T:=T) ep).2.mono (fun u hu=>(zoom_exterior ep T 0).trans_le hu.1)
  · exact continuousOn_const
theorem exact_left_jet {H ε T:ℝ} (ep:0<ε) (Tp:0<T):
    HasDerivAt (compactTrial H ε T) 0 (lo H ε T):=by
  let A:=lo H ε T
  let B:=hi H ε T
  have AB:A<B:=support_order ep Tp
  have E:trialCoreD H ε T A=0:=(zero_endpoint ep Tp).2.2.1
  have J:HasDerivWithinAt (compactTrial H ε T) 0 (Icc A B) A:=by
    have D:=actual_core_jet ep Tp (zoom_exterior (H:=H) ep T 0)
    change HasDerivAt (trialCore H ε T) (trialCoreD H ε T A) A at D
    rw [E] at D
    exact D.hasDerivWithinAt.congr_of_mem (fun u hu=>Set.piecewise_eq_of_mem _ _ _ hu) ⟨le_rfl,AB.le⟩
  have K:HasDerivWithinAt (compactTrial H ε T) 0 (Iic A) A:=by
    have D:HasDerivWithinAt (fun _:ℝ=>(0:ℝ)) 0 (Iic A) A:=(hasDerivAt_const A (0:ℝ)).hasDerivWithinAt
    apply D.congr_of_mem _ (le_refl A)
    intro u hu
    have Ule:u≤A:=hu
    rcases Ule.eq_or_lt with eq|lt
    · rw [eq]
      have F:compactTrial H ε T A=trialCore H ε T A:=Set.piecewise_eq_of_mem _ _ _ ⟨le_rfl,AB.le⟩
      exact F.trans (zero_endpoint ep Tp).1
    · exact Set.piecewise_eq_of_notMem _ _ _ (fun h=>not_lt_of_ge h.1 lt)
  have U:=K.union J
  rw [Iic_union_Icc_eq_Iic AB.le] at U
  exact U.hasDerivAt (Iic_mem_nhds AB)
theorem exact_right_jet {H ε T:ℝ} (ep:0<ε) (Tp:0<T):
    HasDerivAt (compactTrial H ε T) 0 (hi H ε T):=by
  let A:=lo H ε T
  let B:=hi H ε T
  have AB:A<B:=support_order ep Tp
  have E:trialCoreD H ε T B=0:=(zero_endpoint ep Tp).2.2.2
  have J:HasDerivWithinAt (compactTrial H ε T) 0 (Icc A B) B:=by
    have D:=actual_core_jet ep Tp (zoom_exterior (H:=H) ep T 1)
    change HasDerivAt (trialCore H ε T) (trialCoreD H ε T B) B at D
    rw [E] at D
    exact D.hasDerivWithinAt.congr_of_mem (fun u hu=>Set.piecewise_eq_of_mem _ _ _ hu) ⟨AB.le,le_rfl⟩
  have K:HasDerivWithinAt (compactTrial H ε T) 0 (Ici B) B:=by
    have D:HasDerivWithinAt (fun _:ℝ=>(0:ℝ)) 0 (Ici B) B:=(hasDerivAt_const B (0:ℝ)).hasDerivWithinAt
    apply D.congr_of_mem _ (le_refl B)
    intro u hu
    have Ule:B≤u:=hu
    rcases Ule.eq_or_lt with eq|lt
    · rw [←eq]
      have F:compactTrial H ε T B=trialCore H ε T B:=Set.piecewise_eq_of_mem _ _ _ ⟨AB.le,le_rfl⟩
      exact F.trans (zero_endpoint ep Tp).2.1
    · exact Set.piecewise_eq_of_notMem _ _ _ (fun h=>not_lt_of_ge h.2 lt)
  have U:=J.union K
  rw [Icc_union_Ici_eq_Ici AB.le] at U
  exact U.hasDerivAt (Ici_mem_nhds AB)
theorem actual_compact_jet {H ε T:ℝ} (ep:0<ε) (Tp:0<T) (u:ℝ):
    HasDerivAt (compactTrial H ε T) (compactSlope H ε T u) u:=by
  have AB:=support_order (H:=H) ep Tp
  by_cases h:u∈Icc (lo H ε T) (hi H ε T)
  · unfold compactSlope
    rw [Set.piecewise_eq_of_mem _ _ _ h]
    rcases h.1.eq_or_lt with e|e
    · rw [←e]
      have E:trialCoreD H ε T (lo H ε T)=0:=(zero_endpoint ep Tp).2.2.1
      rw [E]
      exact exact_left_jet ep Tp
    · rcases h.2.eq_or_lt with k|k
      · rw [k]
        have E:trialCoreD H ε T (hi H ε T)=0:=(zero_endpoint ep Tp).2.2.2
        rw [E]
        exact exact_right_jet ep Tp
      · exact actual_inside_jet ep Tp ⟨e,k⟩
  · unfold compactSlope
    rw [Set.piecewise_eq_of_notMem _ _ _ h]
    by_cases lt:u<lo H ε T
    · exact actual_below_jet lt
    · have H:hi H ε T<u:=by by_contra n;exact h ⟨le_of_not_gt lt,le_of_not_gt n⟩
      exact actual_above_jet H
theorem genuine_C1_compact {H ε T:ℝ} (ep:0<ε) (Tp:0<T):ContDiff ℝ 1 (compactTrial H ε T):=by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u=>(actual_compact_jet ep Tp u).differentiableAt,?_⟩
  have E:deriv (compactTrial H ε T)=compactSlope H ε T:=funext fun u=>(actual_compact_jet ep Tp u).deriv
  rw [E]
  exact slope_cont ep Tp
theorem true_negative_C1_compact {L H a T δ:ℝ} (lp:0<L) (hp:0<H) (Tp:0<T) (δp:0<δ)
    (ext:a^2*L^2=6*H^6) (q M2:ℝ) (viol:betaIR L H a q M2*T^2< -12):
    ∃f:ℝ→ℝ,ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f⊆Ioo H (H+δ) ∧
      (∃u,0<f u) ∧ actualStaticEnergy L H a q M2 f<0:=by
  obtain ⟨ε,ep,low,high,neg⟩:=arbitrarily_local_negative lp hp Tp δp ext q M2 viol
  refine ⟨compactTrial H ε T,genuine_C1_compact ep Tp,actual_compact_support _ _ _,?_,⟨_,compact_nonzero ep Tp⟩,?_⟩
  · have E:tsupport (compactTrial H ε T)⊆Icc (lo H ε T) (hi H ε T):=closure_minimal compact_support_subset isClosed_Icc
    intro u hu
    exact ⟨low.trans_le (E hu).1,(E hu).2.trans_lt high⟩
  · rw [compact_action_equal ep Tp]
    exact neg
#print axioms genuine_C1_compact
#print axioms true_negative_C1_compact
end AdS5CFT4.Gauge.RNScalar

