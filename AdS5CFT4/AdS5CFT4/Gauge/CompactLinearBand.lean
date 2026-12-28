import AdS5CFT4.Gauge.CompactLinearDysonJet
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.Compact
/-! Arbitrary compact-band continuous linear evolution.
Clamp only the mathematical extension outside the physical
band; within it the coefficient is the original one. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactLinear
open Real Filter Set
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem compact_linear_exists{A:ℝ→End E}{l r0 u:ℝ}
    (H:ContinuousOn A (Icc l u))(R:r0∈Ioo l u)(a:E):
    ∃y:ℝ→E,y r0=a∧∀r∈Ioo l u,HasDerivAt y (A r (y r)) r:=by
  let p:=projIcc l u (R.1.trans R.2).le
  let C:ℝ→End E:=fun r=>A (p r)
  have P:Continuous (fun r:ℝ=>(p r:ℝ)):=continuous_subtype_val.comp continuous_projIcc
  have K:Continuous C:=H.comp_continuous P (fun r=>(p r).2)
  have V:∀r∈Icc l u,C r=A r:=by
    intro r hr
    unfold C p
    rw [projIcc_of_mem (R.1.trans R.2).le hr]
  obtain ⟨M,MB⟩:=(isCompact_Icc.image_of_continuousOn H.norm).bddAbove
  let N:=max 0 M
  have NB:∀r∈Icc l u,‖C r‖≤N:=by
    intro r hr;rw [V r hr]
    exact (MB ⟨r,hr,rfl⟩).trans (le_max_right ..)
  refine ⟨dysonEval C r0 a,dyson_eval_initial C r0 a,?_⟩
  intro r hr
  have D:=dyson_actual_solution K R a (le_max_left 0 M) NB r hr
  rwa [V r ⟨hr.1.le,hr.2.le⟩] at D
#print axioms compact_linear_exists
end AdS5CFT4.Gauge.CompactLinear
