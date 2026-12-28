import AdS5CFT4.Gauge.OpticalSphereLength
import AdS5CFT4.Gauge.SphericalOpticalMetric
/-! Actual boundary-to-boundary causality bound for a selected
regular optical curve in the static Schwarzschild-AdS exterior.
The unit pole e describes the optical hemisphere and the
equator is the physical boundary S³ in E=R⁵. The argument
works for arbitrary angular motion, not just a great circle.
The optical endpoint and C¹ curve class are explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOptical
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Interval Topology
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
structure ExteriorPath(μ a b:ℝ) (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  pole:E
  r : ℝ→ℝ
  dr : ℝ→ℝ
  n : ℝ→E
  dn : ℝ→E
  Y : ℝ→E
  V : ℝ→E
  τ : ℝ→ℝ
  dτ : ℝ→ℝ
  pole_unit:‖pole‖=1
  radial:∀t∈Ioo a b,0<r t∧0<f μ (r t)
  angular:∀t∈Ioo a b,‖n t‖=1∧⟪pole,n t⟫_ℝ=0
  radJet:∀t∈Ioo a b,HasDerivAt r (dr t) t
  angJet:∀t∈Ioo a b,HasDerivAt n (dn t) t
  optical:∀t∈Ioo a b,Y t=opt pole (n t) (r t)
  opticalD:∀t∈Ioo a b,V t=optD pole (n t) (dn t) (r t) (dr t)
  timeJet:∀t∈Ioo a b,HasDerivAt τ (dτ t) t
  future:∀t∈Ioo a b,0≤dτ t
  null:∀t∈Ioo a b,nullQuad μ (r t) (dτ t) (dr t) ‖dn t‖=0
  contY:ContinuousOn Y (Icc a b)
  contV:Continuous V
  contTime:ContinuousOn τ (Icc a b)
  contRate:Continuous dτ
  endpointA:‖Y a‖=1∧⟪pole,Y a⟫_ℝ=0
  endpointB:‖Y b‖=1∧⟪pole,Y b⟫_ℝ=0
variable {μ a b:ℝ}
theorem path_unit (P:ExteriorPath μ a b E)(t:ℝ)(ht:t∈Icc a b):‖P.Y t‖=1:=by
  by_cases A:t=a
  · rw [A];exact P.endpointA.1
  by_cases B:t=b
  · rw [B];exact P.endpointB.1
  have H:t∈Ioo a b:=⟨lt_of_le_of_ne ht.1 (Ne.symm A),lt_of_le_of_ne ht.2 B⟩
  rw [P.optical t H]
  exact unit_opt P.pole_unit (P.angular t H).1 (P.angular t H).2 _
theorem path_optical_jet(P:ExteriorPath μ a b E)(t:ℝ)(ht:t∈Ioo a b):HasDerivAt P.Y (P.V t) t:=by
  have A:P.Y=ᶠ[𝓝 t] (fun u=>opt P.pole (P.n u) (P.r u)):=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact P.optical u hu
  rw [P.opticalD t ht]
  exact (actual_opt_jet (P.radJet t ht) (P.angJet t ht)).congr_of_eventuallyEq A
theorem path_angular_tangent(P:ExteriorPath μ a b E)(t:ℝ)(ht:t∈Ioo a b):
    ⟪P.n t,P.dn t⟫_ℝ=0∧⟪P.pole,P.dn t⟫_ℝ=0:=by
  have A:∀ᶠ u in 𝓝 t,‖P.n u‖=1:=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (P.angular u hu).1
  refine ⟨OpticalSphere.actual_tangent (P.angJet t ht) A,?_⟩
  have J:HasDerivAt (fun u=>⟪P.pole,P.n u⟫_ℝ) (⟪P.pole,P.dn t⟫_ℝ) t:=by
    simpa using HasDerivAt.inner ℝ (hasDerivAt_const t P.pole) (P.angJet t ht)
  have B:(fun u=>⟪P.pole,P.n u⟫_ℝ)=ᶠ[𝓝 t](fun _=>(0:ℝ)):=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (P.angular u hu).2
  exact J.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq B)
theorem path_speed(P:ExteriorPath μ a b E)(hμ:0≤μ)(t:ℝ)(ht:t∈Ioo a b):‖P.V t‖≤P.dτ t:=by
  have ⟨H,G⟩:=P.radial t ht
  have ⟨N,O⟩:=P.angular t ht
  have ⟨T,S⟩:=path_angular_tangent P t ht
  have K:‖P.V t‖^2=P.dr t^2/f0 (P.r t)^2+(P.r t^2/f0 (P.r t))*‖P.dn t‖^2:=by
    rw [P.opticalD t ht]
    exact actual_opt_norm P.pole_unit N O S T _ _
  have J:=optical_compare hμ H G (‖P.dn t‖) (d:=P.dr t)
  rw [←K] at J
  rw [actual_null_time G (P.future t ht) (P.null t ht)]
  have B:=sqrt_le_sqrt J
  simpa only [sqrt_sq (norm_nonneg _)] using B
theorem path_strict_speed(P:ExteriorPath μ a b E)(hμ:0<μ)(t:ℝ)(ht:t∈Ioo a b)
    (hne:P.dr t≠0∨P.dn t≠0):‖P.V t‖<P.dτ t:=by
  have ⟨H,G⟩:=P.radial t ht
  have ⟨N,O⟩:=P.angular t ht
  have ⟨T,S⟩:=path_angular_tangent P t ht
  have K:‖P.V t‖^2=P.dr t^2/f0 (P.r t)^2+(P.r t^2/f0 (P.r t))*‖P.dn t‖^2:=by
    rw [P.opticalD t ht]
    exact actual_opt_norm P.pole_unit N O S T _ _
  have J:=optical_strict hμ H G (show P.dr t≠0∨‖P.dn t‖≠0 from hne.imp id norm_ne_zero_iff.mpr)
  rw [←K] at J
  rw [actual_null_time G (P.future t ht) (P.null t ht)]
  have B:=sqrt_lt_sqrt (sq_nonneg _) J
  simpa only [sqrt_sq (norm_nonneg _)] using B
theorem actual_boundary_time (P:ExteriorPath μ a b E)(ab:a<b)(hμ:0≤μ):
    arccos ⟪P.Y a,P.Y b⟫_ℝ≤P.τ b-P.τ a:=by
  have H:=OpticalSphere.actual_sphere_length ab P.Y P.V P.contY P.contV
    (path_optical_jet P) (path_unit P)
  have D:=intervalIntegral.integral_mono_on_of_le_Ioo ab.le
    (P.contV.norm.intervalIntegrable (μ:=volume) a b) (P.contRate.intervalIntegrable (μ:=volume) a b)
    (path_speed P hμ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab.le P.contTime P.timeJet
    (P.contRate.intervalIntegrable (μ:=volume) a b)] at D
  exact H.trans D
theorem strict_boundary_delay (P:ExteriorPath μ a b E)(ab:a<b)(hμ:0<μ)
    (exists_motion:∃t∈Ioo a b,P.dr t≠0∨P.dn t≠0):
    arccos ⟪P.Y a,P.Y b⟫_ℝ<P.τ b-P.τ a:=by
  obtain ⟨t,ht,hne⟩:=exists_motion
  let g:=fun s=>P.dτ s-‖P.V s‖
  have C:Continuous g:=P.contRate.sub P.contV.norm
  have G:0<g t:=sub_pos.mpr (path_strict_speed P hμ t ht hne)
  have I:IntegrableOn g (Ioo a b):=(C.intervalIntegrable (μ:=volume) a b).1.mono_set Ioo_subset_Ioc_self
  have Q:0<∫s in Ioo a b,g s:=by
    apply (integral_pos_iff_support_of_nonneg_ae _ I).mpr
    · have O:Function.support g∩Ioo a b∈𝓝 t:=by
        have A:∀ᶠ s in 𝓝 t,0<g s:=C.continuousAt.tendsto (Ioi_mem_nhds G)
        filter_upwards [A,Ioo_mem_nhds ht.1 ht.2] with s hs hs2
        exact ⟨hs.ne',hs2⟩
      have N:0<volume (Function.support g∩Ioo a b):=Measure.measure_pos_of_mem_nhds volume O
      have R:MeasurableSet (Function.support g):=(C.measurable (measurableSet_singleton (0:ℝ))).compl
      rw [Measure.restrict_apply R]
      exact N
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
      exact sub_nonneg.mpr (path_speed P hμ.le s hs)
  have J:0<∫s in a..b,g s:=by
    rw [intervalIntegral.integral_of_le ab.le,integral_Ioc_eq_integral_Ioo]
    exact Q
  unfold g at J
  rw [intervalIntegral.integral_sub (P.contRate.intervalIntegrable (μ:=volume) a b) (P.contV.norm.intervalIntegrable (μ:=volume) a b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab.le P.contTime P.timeJet (P.contRate.intervalIntegrable (μ:=volume) a b)] at J
  have H:=OpticalSphere.actual_sphere_length ab P.Y P.V P.contY P.contV (path_optical_jet P) (path_unit P)
  linarith
#print axioms path_optical_jet
#print axioms actual_boundary_time
#print axioms strict_boundary_delay
end AdS5CFT4.Gauge.SphericalOptical
