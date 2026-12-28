import AdS5CFT4.Gauge.RNScalarNearLimit
import Mathlib.Topology.Piecewise
/-! Zero extension of the genuine finite-cutoff scalar trial.
Endpoint values and endpoint first jets vanish. The profile is
continuous, compactly supported in the true exterior, smooth on
each open piece and has the actual a.e. derivative. Its exterior
quadratic action equals the finite logarithmic interval action;
neither the conformal UV boundary nor the degenerate horizon is
touched. This is a real negative test direction, not merely the
formal sign of a near-horizon scaling exponent. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Set MeasureTheory Filter
open scoped Topology Interval
def lo (H ε T:ℝ):ℝ:=zoom H ε T 0
def hi (H ε T:ℝ):ℝ:=zoom H ε T 1
def compactTrial (H ε T:ℝ):ℝ→ℝ:=(Icc (lo H ε T) (hi H ε T)).piecewise (trialCore H ε T) (fun _=>0)
theorem zoom_mono {H ε T:ℝ} (ep:0<ε) (Tp:0<T):StrictMono (zoom H ε T):=by
  intro s t h
  unfold zoom
  simpa [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h Tp)) ep) H
theorem support_order {H ε T:ℝ} (ep:0<ε) (Tp:0<T):lo H ε T<hi H ε T:=zoom_mono ep Tp zero_lt_one
theorem compact_cont {H ε T:ℝ} (ep:0<ε) (Tp:0<T):Continuous (compactTrial H ε T):=by
  unfold compactTrial
  apply continuous_piecewise
  · intro u hu
    rw [frontier_Icc (support_order ep Tp).le] at hu
    rcases hu with h|h
    · rw [h];exact (zero_endpoint ep Tp).1
    · have E:u=hi H ε T:=h
      rw [E];exact (zero_endpoint ep Tp).2.1
  · rw [isClosed_Icc.closure_eq]
    apply (core_continuous (H:=H) (T:=T) ep).1.mono
    intro u hu
    exact (zoom_exterior ep T 0).trans_le hu.1
  · exact continuousOn_const
theorem compact_support_subset {H ε T:ℝ}:
    Function.support (compactTrial H ε T)⊆Icc (lo H ε T) (hi H ε T):=by
  intro u hu
  by_contra h
  apply hu
  exact Set.piecewise_eq_of_notMem _ _ _ h
theorem actual_compact_support (H ε T:ℝ):HasCompactSupport (compactTrial H ε T):=
  isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal compact_support_subset isClosed_Icc)
theorem actual_inside_jet {H ε T u:ℝ} (ep:0<ε) (Tp:0<T) (hu:u∈Ioo (lo H ε T) (hi H ε T)):
    HasDerivAt (compactTrial H ε T) (trialCoreD H ε T u) u:=by
  have E:compactTrial H ε T =ᶠ[𝓝 u] trialCore H ε T:=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr
    exact Set.piecewise_eq_of_mem _ _ _ (Ioo_subset_Icc_self hr)
  exact (actual_core_jet ep Tp ((zoom_exterior ep T 0).trans hu.1)).congr_of_eventuallyEq E
theorem actual_below_jet {H ε T u:ℝ} (h:u<lo H ε T):HasDerivAt (compactTrial H ε T) 0 u:=by
  have E:compactTrial H ε T =ᶠ[𝓝 u] (fun _=>0):=by
    filter_upwards [Iio_mem_nhds h] with r hr
    exact Set.piecewise_eq_of_notMem _ _ _ (fun hp=>not_lt_of_ge hp.1 hr)
  exact (hasDerivAt_const u 0).congr_of_eventuallyEq E
theorem actual_above_jet {H ε T u:ℝ} (h:hi H ε T<u):HasDerivAt (compactTrial H ε T) 0 u:=by
  have E:compactTrial H ε T =ᶠ[𝓝 u] (fun _=>0):=by
    filter_upwards [Ioi_mem_nhds h] with r hr
    exact Set.piecewise_eq_of_notMem _ _ _ (fun hp=>not_lt_of_ge hp.2 hr)
  exact (hasDerivAt_const u 0).congr_of_eventuallyEq E
def actualStaticEnergy (L H a q M2:ℝ) (f:ℝ→ℝ):ℝ:=
  ∫u:ℝ in Ioi H,radialDensity L H a q M2 u (f u) (deriv f u)
theorem compact_action_equal {L H a q M2 ε T:ℝ} (ep:0<ε) (Tp:0<T):
    actualStaticEnergy L H a q M2 (compactTrial H ε T)=exteriorTrialEnergy L H a q M2 ε T:=by
  let A:=lo H ε T; let B:=hi H ε T
  let K:=fun u=>radialDensity L H a q M2 u (trialCore H ε T u) (trialCoreD H ε T u)
  have E:(fun u=>radialDensity L H a q M2 u (compactTrial H ε T u) (deriv (compactTrial H ε T) u))=ᵐ[volume.restrict (Ioi H)]
    (Ioo A B).indicator K:=by
    filter_upwards [(volume.restrict (Ioi H)).ae_ne A,(volume.restrict (Ioi H)).ae_ne B] with u A0 B0
    by_cases h:u∈Ioo A B
    · rw [Set.indicator_of_mem h,(actual_inside_jet ep Tp h).deriv]
      have F:compactTrial H ε T u=trialCore H ε T u:=Set.piecewise_eq_of_mem _ _ _ (Ioo_subset_Icc_self h)
      rw [F]
    · rw [Set.indicator_of_notMem h]
      by_cases hu:u<A
      · rw [(actual_below_jet hu).deriv]
        have F:compactTrial H ε T u=0:=Set.piecewise_eq_of_notMem _ _ _ (fun hp=>not_lt_of_ge hp.1 hu)
        rw [F]
        simp [radialDensity]
      · have uA:A<u:=lt_of_le_of_ne (le_of_not_gt hu) (Ne.symm A0)
        have uB:B<u:=by
          by_contra C
          exact h ⟨uA,lt_of_le_of_ne (le_of_not_gt C) B0⟩
        rw [(actual_above_jet uB).deriv]
        have F:compactTrial H ε T u=0:=Set.piecewise_eq_of_notMem _ _ _ (fun hp=>not_lt_of_ge hp.2 uB)
        rw [F]
        simp [radialDensity]
  unfold actualStaticEnergy exteriorTrialEnergy
  rw [integral_congr_ae E,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
  have F:Ioo A B ∩ Ioi H=Ioo A B:=inter_eq_left.mpr fun u hu=>(zoom_exterior ep T 0).trans hu.1
  rw [F]
  change (∫u:ℝ in Ioo A B,K u)=(∫u in A..B,K u)
  rw [intervalIntegral.integral_of_le (support_order ep Tp).le,integral_Ioc_eq_integral_Ioo]
theorem compact_nonzero {H ε T:ℝ} (ep:0<ε) (Tp:0<T):0<compactTrial H ε T (zoom H ε T (1/2)):=by
  have M:StrictMono (zoom H ε T):=zoom_mono ep Tp
  have P:zoom H ε T (1/2)∈Icc (lo H ε T) (hi H ε T):=
    ⟨(M (by norm_num: (0:ℝ)<1/2)).le,(M (by norm_num:(1/2:ℝ)<1)).le⟩
  unfold compactTrial
  rw [Set.piecewise_eq_of_mem _ _ _ P]
  unfold trialCore
  rw [coord_zoom ep Tp,bump_nonzero]
  exact div_pos (by norm_num) (sqrt_pos.mpr (sub_pos.mpr (zoom_exterior ep T _)))
theorem true_negative_compact {L H a T δ:ℝ} (lp:0<L) (hp:0<H) (Tp:0<T) (δp:0<δ)
    (ext:a^2*L^2=6*H^6) (q M2:ℝ) (viol:betaIR L H a q M2*T^2< -12):
    ∃f:ℝ→ℝ,Continuous f ∧ HasCompactSupport f ∧
      tsupport f⊆Ioo H (H+δ) ∧ (∃u,0<f u) ∧ actualStaticEnergy L H a q M2 f<0:=by
  obtain ⟨ε,ep,low,high,neg⟩:=arbitrarily_local_negative lp hp Tp δp ext q M2 viol
  refine ⟨compactTrial H ε T,compact_cont ep Tp,actual_compact_support _ _ _,?_,⟨_,compact_nonzero ep Tp⟩,?_⟩
  · have E:tsupport (compactTrial H ε T)⊆Icc (lo H ε T) (hi H ε T):=closure_minimal compact_support_subset isClosed_Icc
    intro u hu
    have U:=E hu
    exact ⟨low.trans_le U.1,U.2.trans_lt high⟩
  · rw [compact_action_equal ep Tp]
    exact neg
#print axioms actual_compact_support
#print axioms compact_action_equal
#print axioms true_negative_compact
end AdS5CFT4.Gauge.RNScalar

