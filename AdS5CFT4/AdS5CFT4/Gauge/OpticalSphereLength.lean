import AdS5CFT4.Gauge.OpticalSphereAngle
/-! Actual finite spherical curve length ≥ endpoint angle.
A regularized angular functional has bounded derivative; use
monotonicity against the true speed primitive, then remove the
regularization by continuity of arccos. -/
noncomputable section
namespace AdS5CFT4.Gauge.OpticalSphere
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Interval Topology
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
theorem regularized_length {a b c:ℝ}(ab:a<b)(hc:c∈Ioo (0:ℝ) 1)(Y V:ℝ→E)
    (CY:ContinuousOn Y (Icc a b))(CV:Continuous V)
    (D:∀t∈Ioo a b,HasDerivAt Y (V t) t)(U:∀t∈Icc a b,‖Y t‖=1):
    angleReg c (Y a) (Y b)-angleReg c (Y a) (Y a)≤∫t in a..b,‖V t‖:=by
  let p:=Y a
  have hp:‖p‖=1:=U a ⟨le_rfl,ab.le⟩
  let T:=fun t:ℝ=>∫s in a..t,‖V s‖
  have CT:Continuous T:=by unfold T;exact intervalIntegral.continuous_primitive (μ:=volume) (CV.norm.intervalIntegrable) a
  have A:ContinuousOn (fun t=>angleReg c p (Y t)) (Icc a b):=by
    unfold angleReg
    exact Real.continuous_arccos.comp_continuousOn (((continuousOn_const.inner CY)).const_mul c)
  have J(t:ℝ)(ht:t∈Ioo a b):HasDerivAt (fun s=>T s-angleReg c p (Y s))
      (‖V t‖-angleSlope c p (Y t) (V t)) t:=by
    have E:HasDerivAt T (‖V t‖) t:=by
      exact intervalIntegral.integral_hasDerivAt_right (CV.norm.intervalIntegrable a t)
        CV.norm.stronglyMeasurable.stronglyMeasurableAtFilter CV.norm.continuousAt
    exact E.sub (angle_reg_jet hc hp (U t ⟨ht.1.le,ht.2.le⟩) (D t ht))
  have M:MonotoneOn (fun t=>T t-angleReg c p (Y t)) (Icc a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (CT.continuousOn.sub A)
    · intro t ht
      rw [interior_Icc] at ht
      exact (J t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      change 0≤deriv (fun s=>T s-angleReg c p (Y s)) t
      rw [(J t ht).deriv]
      have N:∀ᶠ s in 𝓝 t,‖Y s‖=1:=by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact U s ⟨hs.1.le,hs.2.le⟩
      have H:=angle_bound hc hp (U t ⟨ht.1.le,ht.2.le⟩) (actual_tangent (D t ht) N)
      exact sub_nonneg.mpr ((le_abs_self _).trans H)
  have H:=M ⟨le_rfl,ab.le⟩ ⟨ab.le,le_rfl⟩ ab.le
  unfold T at H
  dsimp at H
  rw [intervalIntegral.integral_same] at H
  change _≤_
  change angleReg c p (Y b)-angleReg c p (Y a)≤_ 
  linarith
theorem actual_sphere_length {a b:ℝ}(ab:a<b)(Y V:ℝ→E)
    (CY:ContinuousOn Y (Icc a b))(CV:Continuous V)
    (D:∀t∈Ioo a b,HasDerivAt Y (V t) t)(U:∀t∈Icc a b,‖Y t‖=1):
    arccos ⟪Y a,Y b⟫_ℝ≤∫t in a..b,‖V t‖:=by
  let f:=fun c:ℝ=>angleReg c (Y a) (Y b)-angleReg c (Y a) (Y a)
  have C:Continuous f:=by unfold f angleReg;fun_prop
  have P:f 1=arccos ⟪Y a,Y b⟫_ℝ:=by
    unfold f angleReg
    rw [one_mul,one_mul,real_inner_self_eq_norm_sq,U a ⟨le_rfl,ab.le⟩,one_pow,arccos_one,sub_zero]
  have H:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (arccos ⟪Y a,Y b⟫_ℝ)):=by
    rw [←P]
    exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto H
  filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ)),nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with c h hc
  exact regularized_length ab ⟨hc,h⟩ Y V CY CV D U
#print axioms actual_sphere_length
end AdS5CFT4.Gauge.OpticalSphere
