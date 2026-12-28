import AdS5CFT4.Perturbative.StringOrderedTransport
import Mathlib.Topology.Order.ProjIcc
/-! # Path-ordered series solves the original ODE, including at the endpoint
The clipped continuous extension provides actual one-sided derivatives at
the endpoints; no differentiability is inferred from values on an empty
interior or from an assumed fundamental matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax.Ordered
open Set Filter MeasureTheory
open scoped Interval Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem at_zero (B:ℝ→Op E) (v:E):T B v 0=v:=by
  unfold T;rw [tsum_eq_single 0];rfl
  intro n h;obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h;simp [term]
theorem on_interval {B:ℝ→Op E} (C:Continuous B) {R:ℝ} (R0:0≤R) (v:E) {x:ℝ} (X:x∈Icc 0 R):
    HasDerivWithinAt (T B v) (B x (T B v x)) (Icc 0 R) x:=by
  obtain ⟨M,A⟩:=isCompact_Icc (a:=0) (b:=R) |>.bddAbove_image C.norm.continuousOn
  let K:=max 0 M
  have K0:0≤K:=le_max_left _ _
  have Z:∀s∈Icc 0 R,‖B s‖≤K:=fun s h=>(A ⟨s,h,rfl⟩).trans (le_max_right _ _)
  let F:ℝ→E:=fun s=>B s (T B v s)
  have V:ContinuousOn F (Icc 0 R):=C.continuousOn.clm_apply (continuous_T C K0 Z v)
  let extF:=fun s=>F (projIcc 0 R R0 s)
  have CE:Continuous extF:=(continuousOn_iff_continuous_restrict.mp V).comp continuous_projIcc
  have same (s:ℝ) (h:s∈Icc 0 R):extF s=F s:=by simp [extF,projIcc_of_mem R0 h]
  have W (s:ℝ) (h:s∈Icc 0 R):T B v s=v+∫y in (0:ℝ)..s,extF y:=by
    rw [picard C K0 Z v h];congr 1;apply intervalIntegral.integral_congr
    intro y hy;rw [uIcc_of_le h.1] at hy;exact (same y ⟨hy.1,hy.2.trans h.2⟩).symm
  have I:=intervalIntegral.integral_hasDerivAt_right (CE.intervalIntegrable 0 x)
    CE.aestronglyMeasurable.stronglyMeasurableAtFilter CE.continuousAt
  rw [←show extF x=B x (T B v x) from same x X]
  exact (I.const_add v).hasDerivWithinAt.congr (fun s h=>W s h) (W x X)
theorem unique {B:ℝ→Op E} (C:Continuous B) {R:ℝ} (R0:0≤R) {v:E} {u:ℝ→E}
    (D:∀x∈Icc 0 R,HasDerivWithinAt u (B x (u x)) (Icc 0 R) x) (Z:u 0=v):
    EqOn u (T B v) (Icc 0 R):=by
  obtain ⟨K,M⟩:=isCompact_Icc (a:=0) (b:=R) |>.bddAbove_image C.norm.continuousOn
  let b:NNReal:=⟨max 0 K,le_max_left _ _⟩
  have L:∀s∈Icc 0 R,‖B s‖≤b:=fun s h=>(M ⟨s,h,rfl⟩).trans (le_max_right _ _)
  apply ODE_solution_unique_of_mem_Icc_right (s:=fun _=>univ) (v:=fun x y=>B x y) (K:=b)
  · intro x h;exact (B x).lipschitz.weaken (show ‖B x‖₊≤b from L x ⟨h.1,h.2.le⟩) |>.lipschitzOnWith
  · exact fun x h=>(D x h).continuousWithinAt
  · intro x h;apply (D x ⟨h.1,h.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin (a:=x) (s:=Ici x),mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h.2)] with y hy yr
    exact ⟨le_trans h.1 hy,yr⟩
  · simp
  · exact fun x h=>(on_interval C R0 v h).continuousWithinAt
  · intro x h;apply (on_interval C R0 v ⟨h.1,h.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin (a:=x) (s:=Ici x),mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h.2)] with y hy yr
    exact ⟨le_trans h.1 hy,yr⟩
  · simp
  · simpa [at_zero] using Z
end AdS5CFT4.Perturbative.StringLax.Ordered
#print axioms AdS5CFT4.Perturbative.StringLax.Ordered.unique
