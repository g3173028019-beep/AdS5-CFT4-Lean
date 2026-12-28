import AdS5CFT4.Gauge.CompactLinearBand
import AdS5CFT4.Gauge.STULongFiniteUniqueness
import AdS5CFT4.Gauge.STULongFuchsOperator
/-! Genuine evolution over an arbitrary finite exterior band
of the unequal-charge physical longitudinal ODE. The full
fifteen-state coefficient is an actual sum of physical
columns; a convergent Dyson construction yields evolution,
and existing local uniqueness applies on the entire band. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Set Filter AdS5CFT4.Moduli.STU
open scoped BigOperators Topology
open AdS5CFT4.Gauge.CompactLinear
def physicalOperator(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(r:ℝ):State15→L[ℂ]State15:=
  ∑j:Fin 15,fuchsRankOne j (physSlope Q h qp s k (r,stdVec j))
theorem physical_operator_read(Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(s k:ℂ)(r:ℝ)(a:State15):
    physicalOperator Q h qp s k r a=physSlope Q h qp s k (r,a):=by
  unfold physicalOperator
  change (ContinuousLinearMap.apply ℂ State15 a) (∑j:Fin 15,fuchsRankOne j (physSlope Q h qp s k (r,stdVec j)))=_
  rw [map_sum,actual_physical_column_sum]
  simp [fuchsRankOne]
theorem actual_physical_operator_cont{Q:Charge}{h a b:ℝ}(hp:0<h)(ha:h<a)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:s.re≠0){k:ℝ}(hk:k≠0):
    ContinuousOn (physicalOperator Q h qp s (k:ℂ)) (Icc a b):=by
  unfold physicalOperator
  apply continuousOn_finsetSum
  intro j hj
  apply ((fuchsRankOne j).continuous.comp_continuousOn _)
  intro r hr
  have D:ContinuousAt (physSlope Q h qp s (k:ℂ)) (r,stdVec j):=
    (actual_complex_phys_smooth hp (ha.trans_le hr.1) qp temp s k hk hs (stdVec j)).continuousAt
  exact (D.comp (f:=fun t:ℝ=>(t,stdVec j)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
theorem actual_full_band_evolution{Q:Charge}{h l r0 u:ℝ}(hp:0<h)(hl:h<l)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:s.re≠0){k:ℝ}(hk:k≠0)
    (R:r0∈Ioo l u)(a:State15):
    ∃y:ℝ→State15,y r0=a∧∀r∈Ioo l u,HasDerivAt y (physSlope Q h qp s (k:ℂ) (r,y r)) r:=by
  let A:ℝ→State15→L[ℝ]State15:=fun r=>(physicalOperator Q h qp s (k:ℂ) r).restrictScalars ℝ
  have H:ContinuousOn A (Icc l u):=
    (ContinuousLinearMap.continuous_restrictScalars ℝ : Continuous (fun A:State15→L[ℂ]State15=>A.restrictScalars ℝ)).comp_continuousOn (actual_physical_operator_cont hp hl qp temp hs hk)
  obtain ⟨y,Y,J⟩:=compact_linear_exists H R a
  refine ⟨y,Y,?_⟩
  intro r hr
  have D:=J r hr
  change HasDerivAt y (physicalOperator Q h qp s (k:ℂ) r (y r)) r at D
  rwa [physical_operator_read] at D
#print axioms actual_full_band_evolution
end AdS5CFT4.Gauge.STULongDual
