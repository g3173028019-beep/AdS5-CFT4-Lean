import AdS5CFT4.Perturbative.QSCOmegaNormalizedLocal

/-! The actual measured short-cut source has ω03=ω12 once first
left-right physical gluing holds. Hence the same equality for
the constant zero mode propagates to the full coth field and
its genuine regular bank limit. This is not a fitted matrix ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_physical_holder_regular_skew(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (S:Wᵀ= -W)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (v:ℝ)(V:v∈Ioo (-2*g) (2*g)):
    (omegaPhysicalRegular g q qt W v)ᵀ= -(omegaPhysicalRegular g q qt W v):=by
  unfold omegaPhysicalRegular
  apply omega_regular_skew _ _ _ _ _ _ (omega_constant_skew g q qt W S)
  · exact fun _ _=>omega_negative_wedge_skew _ _
  · exact ⟨Omega.expReal_strictMono.monotone V.1.le,Omega.expReal_strictMono.monotone V.2.le⟩
  · exact (omega_physical_holders g G q qt Q T M M0 H).2 v V

theorem omega_wedge_equal_physical(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4)
    (S:∀v∈Ioo (-2*g) (2*g),(omegaPhysicalRegular g q qt W v)ᵀ=
      -(omegaPhysicalRegular g q qt W v))
    (J:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W v*ᵥchiAction (q v)=qt v)
    (v:ℝ)(V:v∈Ioo (-2*g) (2*g)):
    Omega.cutWedge q qt 0 3 v=Omega.cutWedge q qt 1 2 v:=by
  have H:=normalized_wedge_equal (q v) (qt v) _ (S v V) (J v V)
  simp [Qwedge,vecMulVec,Omega.cutWedge] at *
  linear_combination -H

theorem omega_actual_entry_equal(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4)
    (S:W 0 3=W 1 2)
    (E:∀v∈Ioo (-2*g) (2*g),Omega.cutWedge q qt 0 3 v=Omega.cutWedge q qt 1 2 v)
    (u:ℂ):Omega.actualOmega g q qt W u 0 3=Omega.actualOmega g q qt W u 1 2:=by
  unfold Omega.actualOmega Omega.rawOmega
  rw [S]
  have H:(∫v in Omega.rapiditySegment g,Omega.omegaKernel u v*Omega.cutWedge q qt 0 3 v)=
      ∫v in Omega.rapiditySegment g,Omega.omegaKernel u v*Omega.cutWedge q qt 1 2 v:=by
    unfold Omega.rapiditySegment
    rw [←restrict_Ioo_eq_restrict_Icc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (-2*g) (2*g)) measurableSet_Ioo] with v V
    rw [E v V]
  rw [H]

theorem omega_physical_regular_equal(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (S:W 0 3=W 1 2)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (E:∀v∈Ioo (-2*g) (2*g),Omega.cutWedge q qt 0 3 v=Omega.cutWedge q qt 1 2 v)
    (v:ℝ)(V:v∈Ioo (-2*g) (2*g)):
    omegaPhysicalRegular g q qt W v 0 3=omegaPhysicalRegular g q qt W v 1 2:=by
  have A:=omega_physical_holder_regular_limit g G q qt W v Q T V M M0 H 0 3
  have B:=omega_physical_holder_regular_limit g G q qt W v Q T V M M0 H 1 2
  have J:=A.congr (fun e=>by rw [omega_actual_entry_equal g q qt W S E,omega_actual_entry_equal g q qt W S E])
  exact tendsto_nhds_unique J B

theorem omega_normalized_regular_left_right(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (S:omegaLeftRight W)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (J:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W v*ᵥchiAction (q v)=qt v)
    (v:ℝ)(V:v∈Ioo (-2*g) (2*g)):
    omegaLeftRight (omegaPhysicalRegular g q qt W v):=by
  have A:=omega_physical_holder_regular_skew g G q qt W S.1 Q T M M0 H
  exact ⟨A v V,omega_physical_regular_equal g G q qt W S.2 Q T M M0 H
      (omega_wedge_equal_physical g q qt W A J) v V⟩

#print axioms omega_actual_entry_equal
#print axioms omega_normalized_regular_left_right
end AdS5CFT4.Perturbative.QSC.MixedQ
