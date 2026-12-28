import AdS5CFT4.Gauge.STUOpticalAllIngoing
import AdS5CFT4.Gauge.STUOpticalAllUVData
import Mathlib.Topology.Order.LeftRight
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology
def closedIntervalField {E:Type*}(a b:E)(f:ℝ→E)(u:ℝ):E:=if u≤0 then a else if 1≤u then b else f u
theorem closedInterval_left{E:Type*}(a b:E)(f:ℝ→E){u:ℝ}(H:u≤0):closedIntervalField a b f u=a:=by simp [closedIntervalField,H]
theorem closedInterval_right{E:Type*}(a b:E)(f:ℝ→E){u:ℝ}(H:1≤u):closedIntervalField a b f u=b:=by simp [closedIntervalField,H,show ¬u≤0 by linarith]
theorem closedInterval_inside{E:Type*}(a b:E)(f:ℝ→E){u:ℝ}(H:u∈Ioo (0:ℝ) 1):closedIntervalField a b f u=f u:=by simp [closedIntervalField,not_le.mpr H.1,not_le.mpr H.2]
theorem closedInterval_cont{E:Type*}[TopologicalSpace E](a b:E)(f:ℝ→E)
    (A:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 a))(B:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 b))
    (C:∀u∈Ioo (0:ℝ) 1,ContinuousAt f u):Continuous (closedIntervalField a b f):=by
  apply continuous_iff_continuousAt.mpr
  intro u
  rcases lt_trichotomy u 0 with H|rfl|H
  · change Tendsto _ _ _
    rw [closedInterval_left a b f H.le]
    apply tendsto_const_nhds.congr'
    filter_upwards [Iio_mem_nhds H] with t ht
    exact (closedInterval_left a b f ht.le).symm
  · apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · change Tendsto _ _ _
      rw [closedInterval_left a b f le_rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t (ht:t<0)
      exact (closedInterval_left a b f ht.le).symm
    · change Tendsto _ _ _
      rw [closedInterval_left a b f le_rfl]
      apply A.congr'
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      exact (closedInterval_inside a b f ht).symm
  · rcases lt_trichotomy u 1 with H1|rfl|H1
    · change Tendsto _ _ _
      rw [closedInterval_inside a b f ⟨H,H1⟩]
      apply (C u ⟨H,H1⟩).tendsto.congr'
      filter_upwards [Ioo_mem_nhds H H1] with t ht
      exact (closedInterval_inside a b f ht).symm
    · apply continuousAt_iff_continuous_left'_right'.mpr
      constructor
      · change Tendsto _ _ _
        rw [closedInterval_right a b f le_rfl]
        apply B.congr'
        filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
        exact (closedInterval_inside a b f ht).symm
      · change Tendsto _ _ _
        rw [closedInterval_right a b f le_rfl]
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with t (ht:1<t)
        exact (closedInterval_right a b f ht.le).symm
    · change Tendsto _ _ _
      rw [closedInterval_right a b f H1.le]
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioi_mem_nhds H1] with t ht
      exact (closedInterval_right a b f ht.le).symm
theorem actual_optical_closed_field{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (D:OpticalUVData (canonical (ingoingEF U hp qp temp) hp qp temp)):
    Continuous (closedIntervalField D.src c (ingoingEF U hp qp temp).a):=by
  apply closedInterval_cont
  · exact tendsto_pi_nhds.mpr (optical_actual_ef_source (ingoingEF U hp qp temp) hp qp temp D)
  · exact tendsto_pi_nhds.mpr (ingoing_horizon_a U hp qp temp)
  · intro u hu
    exact continuousAt_pi.mpr (fun i=>((ingoingEF U hp qp temp).aj u hu i).continuousAt)
#print axioms actual_optical_closed_field
end AdS5CFT4.Gauge.STUOpticalAll
