import AdS5CFT4.Gauge.STULongParamEvansBasis
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
theorem evans_neutral_of_eq{Q:Charge}{qp:∀i,0≤Q i}(B:IngoingBasis Q 1 qp 2 4)(E:Q=0):sourceEvans B≠0:=by
  subst Q
  exact neutral_evans_nonzero B
theorem actual_param_evans_neighborhood:
    ∃ε:ℝ,0<ε∧∀q:ParamQ,q.val<ε→
      ∃B:IngoingBasis (paramQ q) 1 (param_charge_pos q) 2 4,sourceEvans B≠0:=by
  obtain ⟨B,_,C⟩:=actual_param_evans_basis
  have Z:sourceEvans (B paramZero)≠0:=evans_neutral_of_eq _ param_zero
  have E:∀ᶠ q in 𝓝 paramZero,sourceEvans (B q)≠0:=C.continuousAt.eventually_ne Z
  obtain ⟨ε,ep,H⟩:=Metric.mem_nhds_iff.mp E
  refine ⟨ε,ep,?_⟩
  intro q Q
  have D:q∈Metric.ball paramZero ε:=by
    rw [Metric.mem_ball,Subtype.dist_eq]
    change dist q.val (0:ℝ)<ε
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg q.property.1]
  exact ⟨B q,H D⟩
theorem actual_unequal_evans_exists:
    ∃q:ParamQ,0<q.val∧Pairwise (fun i j:N=>paramQ q i≠paramQ q j)∧
      ∃B:IngoingBasis (paramQ q) 1 (param_charge_pos q) 2 4,sourceEvans B≠0:=by
  obtain ⟨ε,ep,H⟩:=actual_param_evans_neighborhood
  let x:ℝ:=min (ε/2) (1/20)
  have xp:0<x:=lt_min (by positivity) (by norm_num)
  have xu:x≤(1/10:ℝ):=(min_le_right ..).trans (by norm_num)
  let q:ParamQ:=⟨x,⟨xp.le,xu⟩⟩
  have Q:q.val<ε:=by change x<ε;exact (min_le_left ..).trans_lt (by linarith)
  exact ⟨q,xp,param_distinct q xp,H q Q⟩
#print axioms actual_param_evans_neighborhood
#print axioms actual_unequal_evans_exists
end AdS5CFT4.Gauge.STULongDual
