import AdS5CFT4.Perturbative.QSCOmegaPfaffianGluing

/-! Original Qω field in the original rapidity variable. The actual
constant W+moment is its independently established large-positive-u
limit. The PV matrix is exactly the true bank half-sum if the measured
point-relative cut regularity holds. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

def omegaPhysicalRegular(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4)(v:ℝ):Mat4:=
  omegaRegular (Omega.cutLo g) (Omega.cutHi g) (omegaConstant g q qt W)
    (I/(2*Real.pi)) (omegaExpDensity q qt) (Omega.expReal v)

theorem omega_physical_regular_entry(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4)(v:ℝ)
    (R:Integrable (omegaSubPV (omegaExpDensity q qt) (Omega.expReal v))
      (cutMeasure (Omega.cutLo g) (Omega.cutHi g)))(i j:Fin 4):
    omegaPhysicalRegular g q qt W v i j=
      Omega.omegaPV g (Omega.cutWedge q qt i j) v+W i j:=by
  unfold omegaPhysicalRegular omegaRegular omegaConstant
  change W i j+Omega.momentMatrix g q qt i j+I/(2*Real.pi)*
    ((∫y,omegaSubPV (omegaExpDensity q qt) (Omega.expReal v) y
      ∂cutMeasure (Omega.cutLo g) (Omega.cutHi g)) i j+
      (Omega.PVlog (Omega.cutLo g) (Omega.cutHi g) (Omega.expReal v):ℂ)*
        omegaExpDensity q qt (Omega.expReal v) i j)=_
  rw [omega_integral_entry _ R]
  unfold Omega.omegaPV Omega.PVvalue Omega.momentMatrix omegaSubPV
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,omega_exp_entry]
  simp_rw [div_eq_mul_inv,mul_comm (((Omega.expReal v:ℂ)-(↑(_):ℂ))⁻¹)]
  ring

theorem omega_physical_regular_limit(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)(v:ℝ)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (V:v∈Ioo (-2*g) (2*g))(M:ℝ)(M0:0≤M)
    (L:∀y∈Omega.cutSegment g,‖omegaExpDensity q qt y-omegaExpDensity q qt (Omega.expReal v)‖≤
      M*|y-Omega.expReal v|)
    (R:Integrable (omegaSubPV (omegaExpDensity q qt) (Omega.expReal v))
      (cutMeasure (Omega.cutLo g) (Omega.cutHi g)))(i j:Fin 4):
    Tendsto (fun e:ℝ=>(Omega.actualOmega g q qt W (Omega.lowerBank v e) i j+
      Omega.actualOmega g q qt W (Omega.upperBank v e) i j)/2)
      (𝓝[>] 0) (𝓝 (omegaPhysicalRegular g q qt W v i j)):=by
  rw [omega_physical_regular_entry g q qt W v R]
  have K:∀y∈Omega.cutSegment g,‖Omega.densityInExp (Omega.cutWedge q qt i j) y-
      Omega.densityInExp (Omega.cutWedge q qt i j) (Omega.expReal v)‖≤M*|y-Omega.expReal v|:=by
    intro y Y
    simpa only [←omega_exp_entry,Matrix.sub_apply] using
      (Matrix.norm_apply_le_norm (omegaExpDensity q qt y-omegaExpDensity q qt (Omega.expReal v))
        (i:=i) (j:=j)).trans (L y Y)
  have H:=(Omega.actual_omega_mean_limit g G _ (Omega.cutWedge_cont g q qt Q T i j)
    v M V M0 K).add_const (W i j)
  apply H.congr
  intro e
  unfold Omega.actualOmega
  ring

theorem exp_log_cut_inverse(g:ℝ)(y:ℝ)(Y:y∈Ioo (Omega.cutLo g) (Omega.cutHi g)):
    Real.log y/(2*Real.pi)∈Ioo (-2*g) (2*g) ∧
      Omega.expReal (Real.log y/(2*Real.pi))=y:=by
  have Y0:0<y:=(Real.exp_pos _).trans Y.1
  have E:Omega.expReal (Real.log y/(2*Real.pi))=y:=by
    unfold Omega.expReal
    rw [mul_div_cancel₀ _ (by positivity:2*Real.pi≠0),Real.exp_log Y0]
  constructor
  · constructor
    · apply Omega.expReal_strictMono.lt_iff_lt.mp
      rw [E]
      exact Y.1
    · apply Omega.expReal_strictMono.lt_iff_lt.mp
      rw [E]
      exact Y.2
  · exact E

theorem physical_Qomega_Pf_constant(g:ℝ)(G:0<g)(p r qt:ℝ→Vec4)(C:ℝ→Mat4)(W:Mat4)
    (Q:∀i,ContinuousOn (fun v=>Omega.cutQ r C v i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun v=>qt v i) (Omega.rapiditySegment g))
    (S:Wᵀ= -W)
    (B:Integrable (omegaDivPol (omegaExpDensity (Omega.cutQ r C) qt))
      ((cutMeasure (Omega.cutLo g) (Omega.cutHi g)).prod (cutMeasure (Omega.cutLo g) (Omega.cutHi g))))
    (R:∀v∈Ioo (-2*g) (2*g),Integrable (omegaSubPV (omegaExpDensity (Omega.cutQ r C) qt) (Omega.expReal v))
      (cutMeasure (Omega.cutLo g) (Omega.cutHi g)))
    (D:∀v∈Ioo (-2*g) (2*g),det (C v)≠0)
    (P:∀v∈Ioo (-2*g) (2*g),r v⬝ᵥp v=0)
    (J:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g (Omega.cutQ r C) qt W v*ᵥ
      upQ (p v) (C v)=qt v)
    (u:ℂ)(U:Omega.OffCut g (Omega.expCoord u)):
    omegaPf (Omega.actualOmega g (Omega.cutQ r C) qt W u)=
      omegaPf (omegaConstant g (Omega.cutQ r C) qt W):=by
  rw [omega_actual_field g G _ qt W Q T u U]
  let logCoord:ℝ→ℝ:=fun y=>Real.log y/(2*Real.pi)
  apply omega_Pf_from_gluing (Omega.cutLo g) (Omega.cutHi g) _ _
    (omegaExpDensity (Omega.cutQ r C) qt) _ (omega_constant_skew g _ qt W S)
    (omega_exp_cont g G _ qt Q T) U B (p∘logCoord) (r∘logCoord) (qt∘logCoord) (C∘logCoord)
  · intro x _
    rfl
  · exact fun x X=>D _ (exp_log_cut_inverse g x X).1
  · exact fun x X=>P _ (exp_log_cut_inverse g x X).1
  · intro x X
    obtain ⟨V,E⟩:=exp_log_cut_inverse g x X
    simpa only [E] using R _ V
  · intro x X
    obtain ⟨V,E⟩:=exp_log_cut_inverse g x X
    have H:=J _ V
    unfold omegaPhysicalRegular at H
    rw [E] at H
    exact H

#print axioms omega_physical_regular_limit
#print axioms physical_Qomega_Pf_constant
end AdS5CFT4.Perturbative.QSC.MixedQ
