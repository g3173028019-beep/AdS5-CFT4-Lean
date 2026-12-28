import AdS5CFT4.Perturbative.QSCOmegaNormalizedSpectral

/-! Direct normalized χ-raising version of actual Qω Pfaffian
reduction. This uses the real cut matrix wedge, measured PV and
Fubini already proven, and first lower-index nonlinear gluing only. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem normalized_local_Pf_density(a b:ℝ)(W:Mat4)(c:ℂ)(F:ℝ→Mat4)(x:ℝ)
    (q qt:Vec4)(J:F x= -(Qwedge q qt))
    (R:Integrable (omegaSubPV F x) (cutMeasure a b))
    (S:(omegaRegular a b W c F x)ᵀ= -(omegaRegular a b W c F x))
    (G:omegaRegular a b W c F x*ᵥchiAction q=qt):
    omegaPfDensity a b W c F x=0:=by
  have P:omegaPf (F x)=0:=by rw [J,omega_negative_wedge_pf]
  rw [←omega_Pf_regular_density a b W c F x P R,J]
  let M:=omegaRegular a b W c F x
  change omegaPol M (-(Qwedge q qt))=0
  rw [show omegaPol M (-(Qwedge q qt))= -(omegaPol M (Qwedge q qt)) from (omegaPolLin M).map_neg _,
    ←G,omega_pol_wedge_gluing M S,dotProduct_comm,chiAction_null]
  simp

theorem normalized_omega_Pf_constant(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (S:Wᵀ= -W)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (J:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W v*ᵥchiAction (q v)=qt v)
    (u:ℂ)(U:Omega.OffCut g (Omega.expCoord u)):
    omegaPf (Omega.actualOmega g q qt W u)=omegaPf (omegaConstant g q qt W):=by
  obtain ⟨B,R⟩:=omega_physical_holders g G q qt Q T M M0 H
  rw [omega_actual_field g G q qt W Q T u U]
  refine omega_Pf_constant (Omega.cutLo g) (Omega.cutHi g) (omegaConstant g q qt W)
    (I/(2*Real.pi)) (omegaExpDensity q qt) (Omega.expCoord u)
    (omega_exp_cont g G q qt Q T) U (fun _ _=>omega_negative_wedge_pf _ _) B ?_
  change ∀ᵐx ∂volume.restrict (Icc (Omega.cutLo g) (Omega.cutHi g)),
    omegaPfDensity (Omega.cutLo g) (Omega.cutHi g) (omegaConstant g q qt W) (I/(2*Real.pi))
      (omegaExpDensity q qt) x=0
  rw [←restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (Omega.cutLo g) (Omega.cutHi g)) measurableSet_Ioo] with x X
  let v:=Real.log x/(2*Real.pi)
  obtain ⟨V,E⟩:=exp_log_cut_inverse g x X
  have RR:=R v V
  rw [show Omega.expReal v=x from E] at RR
  have K:omegaRegular (Omega.cutLo g) (Omega.cutHi g) (omegaConstant g q qt W) (I/(2*Real.pi))
      (omegaExpDensity q qt) x=omegaPhysicalRegular g q qt W v:=by
    unfold omegaPhysicalRegular
    rw [show Omega.expReal v=x from E]
  have Eq:omegaExpDensity q qt x= -(Qwedge (q v) (qt v)):=rfl
  exact normalized_local_Pf_density (Omega.cutLo g) (Omega.cutHi g) (omegaConstant g q qt W)
    (I/(2*Real.pi)) (omegaExpDensity q qt) x (q v) (qt v) Eq RR
    (by rw [K];exact omega_physical_holder_regular_skew g G q qt W S Q T M M0 H v V)
    (by rw [K];exact J v V)


#print axioms normalized_omega_Pf_constant
end AdS5CFT4.Perturbative.QSC.MixedQ
