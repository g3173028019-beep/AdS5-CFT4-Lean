import AdS5CFT4.Perturbative.QSCOmegaHolderPV

/-! The global half-Hölder regularity of the original cut source
supplies both formerly explicit L1 hypotheses. True interior PV
half-sums and the off-cut nonlinear Pf reduction are simultaneous. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_physical_holders(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)
    (Q:∀i,ContinuousOn (fun v=>q v i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun v=>qt v i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)(H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|):
    Integrable (omegaDivPol (omegaExpDensity q qt))
      ((cutMeasure (Omega.cutLo g) (Omega.cutHi g)).prod (cutMeasure (Omega.cutLo g) (Omega.cutHi g))) ∧
      ∀v∈Ioo (-2*g) (2*g),Integrable (omegaSubPV (omegaExpDensity q qt) (Omega.expReal v))
        (cutMeasure (Omega.cutLo g) (Omega.cutHi g)):=by
  have A:Omega.cutLo g≤Omega.cutHi g:=Omega.expReal_strictMono.monotone (by linarith)
  have C:=omega_exp_cont g G q qt Q T
  constructor
  · exact omega_divpol_holder_integrable _ _ A _ C
      (fun x _=>omega_negative_wedge_pf _ _) M M0 H
  · intro v V
    have X:Omega.expReal v∈Omega.cutSegment g:=
      ⟨Omega.expReal_strictMono.monotone V.1.le,Omega.expReal_strictMono.monotone V.2.le⟩
    exact omega_sub_holder_fiber _ _ _ C _ M X M0 (H _ X)

theorem omega_physical_holder_regular_limit(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)(v:ℝ)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (V:v∈Ioo (-2*g) (2*g))(M:ℝ)(M0:0≤M)
    (L:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)(i j:Fin 4):
    Tendsto (fun e:ℝ=>(Omega.actualOmega g q qt W (Omega.lowerBank v e) i j+
      Omega.actualOmega g q qt W (Omega.upperBank v e) i j)/2)
      (𝓝[>] 0) (𝓝 (omegaPhysicalRegular g q qt W v i j)):=by
  rw [omega_physical_regular_entry g q qt W v ((omega_physical_holders g G q qt Q T M M0 L).2 v V)]
  have X:Omega.expReal v∈Omega.cutSegment g:=
    ⟨Omega.expReal_strictMono.monotone V.1.le,Omega.expReal_strictMono.monotone V.2.le⟩
  have K:∀y∈Omega.cutSegment g,‖Omega.densityInExp (Omega.cutWedge q qt i j) y-
      Omega.densityInExp (Omega.cutWedge q qt i j) (Omega.expReal v)‖≤M*Real.sqrt |y-Omega.expReal v|:=by
    intro y Y
    simpa only [←omega_exp_entry,Matrix.sub_apply] using
      (Matrix.norm_apply_le_norm (omegaExpDensity q qt y-omegaExpDensity q qt (Omega.expReal v))
        (i:=i) (j:=j)).trans (L _ X y Y)
  have H:=(omega_holder_actual_mean g G _ (Omega.cutWedge_cont g q qt Q T i j)
    v M V M0 K).add_const (W i j)
  apply H.congr
  intro e
  unfold Omega.actualOmega
  ring

theorem physical_Qomega_Pf_holder(g:ℝ)(G:0<g)(p r qt:ℝ→Vec4)(C:ℝ→Mat4)(W:Mat4)
    (Q:∀i,ContinuousOn (fun v=>Omega.cutQ r C v i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun v=>qt v i) (Omega.rapiditySegment g))
    (S:Wᵀ= -W)(M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity (Omega.cutQ r C) qt y-omegaExpDensity (Omega.cutQ r C) qt x‖≤M*Real.sqrt |y-x|)
    (D:∀v∈Ioo (-2*g) (2*g),det (C v)≠0)
    (P:∀v∈Ioo (-2*g) (2*g),r v⬝ᵥp v=0)
    (J:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g (Omega.cutQ r C) qt W v*ᵥ
      upQ (p v) (C v)=qt v)
    (u:ℂ)(U:Omega.OffCut g (Omega.expCoord u)):
    omegaPf (Omega.actualOmega g (Omega.cutQ r C) qt W u)=
      omegaPf (omegaConstant g (Omega.cutQ r C) qt W):=by
  obtain ⟨B,R⟩:=omega_physical_holders g G _ qt Q T M M0 H
  exact physical_Qomega_Pf_constant g G p r qt C W Q T S B R D P J u U

#print axioms omega_physical_holders
#print axioms omega_physical_holder_regular_limit
#print axioms physical_Qomega_Pf_holder
end AdS5CFT4.Perturbative.QSC.MixedQ
