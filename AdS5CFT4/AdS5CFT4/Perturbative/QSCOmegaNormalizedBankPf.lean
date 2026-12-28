import AdS5CFT4.Perturbative.QSCOmegaNormalizedPfReduction

/-! The actual upper cut bank, its Pfaffian, and the true regular
half-sum share the same Pf when first physical gluing holds.
The conclusion follows from genuine measured bank limits and
quadratic wedge invariance, not from taking Pf of a formal mean. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

def omegaPhysicalUpper(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4)(v:ℝ):Mat4:=
  omegaPhysicalRegular g q qt W v+(-1/2:ℂ) • Qwedge (q v) (qt v)

theorem omega_physical_upper_entry_limit(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (v:ℝ)(V:v∈Ioo (-2*g) (2*g))(i j:Fin 4):
    Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.upperBank v e) i j)
      (𝓝[>] 0) (𝓝 (omegaPhysicalUpper g q qt W v i j)):=by
  have A:=omega_physical_holder_regular_limit g G q qt W v Q T V M M0 H i j
  have B:=(Omega.actualOmega_jump g G q qt W Q T v V i j).div_const 2
  have L:=A.sub B
  have E:omegaPhysicalRegular g q qt W v i j-(q v i*qt v j-qt v i*q v j)/2=
      omegaPhysicalUpper g q qt W v i j:=by
    simp [omegaPhysicalUpper,Qwedge,vecMulVec,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [E] at L
  apply L.congr
  intro e
  ring

theorem omega_physical_upper_matrix_limit(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (v:ℝ)(V:v∈Ioo (-2*g) (2*g)):
    Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.upperBank v e))
      (𝓝[>] 0) (𝓝 (omegaPhysicalUpper g q qt W v)):=by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact omega_physical_upper_entry_limit g G q qt W Q T M M0 H v V i j

theorem omegaPf_cont:Continuous omegaPf:=by
  unfold omegaPf
  fun_prop

theorem omega_physical_upper_pf(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (S:Wᵀ= -W)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (J:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W v*ᵥchiAction (q v)=qt v)
    (v:ℝ)(V:v∈Ioo (-2*g) (2*g)):
    omegaPf (omegaPhysicalUpper g q qt W v)=omegaPf (omegaConstant g q qt W):=by
  have L: Tendsto (fun e:ℝ=>omegaPf (Omega.actualOmega g q qt W (Omega.upperBank v e)))
      (𝓝[>] 0) (𝓝 (omegaPf (omegaPhysicalUpper g q qt W v))) :=
    omegaPf_cont.continuousAt.tendsto.comp (omega_physical_upper_matrix_limit g G q qt W Q T M M0 H v V)
  have A: Tendsto (fun e:ℝ=>omegaPf (Omega.actualOmega g q qt W (Omega.upperBank v e)))
      (𝓝[>] 0) (𝓝 (omegaPf (omegaConstant g q qt W))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with e E
    have U:Omega.OffCut g (Omega.expCoord (Omega.upperBank v e)):=by
      rw [Omega.expCoord_upper v e E]
      exact Omega.offCut_upper _ _ _ E
    exact (normalized_omega_Pf_constant g G q qt W S Q T M M0 H J _ U).symm
  exact tendsto_nhds_unique L A

theorem omega_physical_regular_pf(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (S:Wᵀ= -W)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (J:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W v*ᵥchiAction (q v)=qt v)
    (v:ℝ)(V:v∈Ioo (-2*g) (2*g)):
    omegaPf (omegaPhysicalRegular g q qt W v)=omegaPf (omegaConstant g q qt W):=by
  have A:=omega_physical_upper_pf g G q qt W S Q T M M0 H J v V
  unfold omegaPhysicalUpper at A
  rw [normalized_bank_Pf _ _ _ (omega_physical_holder_regular_skew g G q qt W S Q T M M0 H v V)
    (J v V)] at A
  exact A

#print axioms omega_physical_upper_matrix_limit
#print axioms omega_physical_regular_pf
end AdS5CFT4.Perturbative.QSC.MixedQ
