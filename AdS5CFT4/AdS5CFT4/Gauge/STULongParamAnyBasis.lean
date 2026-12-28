import AdS5CFT4.Gauge.STULongParamEvansNonzero
import AdS5CFT4.Gauge.STULongGaugePhysicalResponse
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
theorem param_evans_nonzero_any_basis(q:ParamQ)
    (B0 B:IngoingBasis (paramQ q) 1 (param_charge_pos q) 2 4)(H:sourceEvans B0≠0):sourceEvans B≠0:=by
  intro E
  have hp:(0:ℝ)<1:=by norm_num
  have hs:(0:ℝ)<(2:ℂ).re:=by norm_num
  have hk:(4:ℝ)≠0:=by norm_num
  have V:=(actual_source_free_class_iff hp (param_temp_pos q) hs hk B).mp E
  exact H ((actual_source_free_class_iff hp (param_temp_pos q) hs hk B0).mpr V)
theorem actual_small_unequal_any_basis:
    ∃ε:ℝ,0<ε∧∀q:ParamQ,q.val<ε→∀B:IngoingBasis (paramQ q) 1 (param_charge_pos q) 2 4,sourceEvans B≠0:=by
  obtain ⟨ε,ep,H⟩:=actual_param_evans_neighborhood
  refine ⟨ε,ep,?_⟩
  intro q hq B
  obtain ⟨B0,N⟩:=H q hq
  exact param_evans_nonzero_any_basis q B0 B N
#print axioms param_evans_nonzero_any_basis
#print axioms actual_small_unequal_any_basis
end AdS5CFT4.Gauge.STULongDual
