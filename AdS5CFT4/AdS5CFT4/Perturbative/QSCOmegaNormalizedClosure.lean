import AdS5CFT4.Perturbative.QSCOmegaNormalizedBankPf

/-! Full two-index physical Qω consistency follows from the lower-index
gluing on the actual regular cut plus the skew left-right zero-mode
shape and a single unit-Pf asymptotic normalization. The entire
off-cut field and both true cut banks have the required constraints. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_actual_skew(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4)(S:Wᵀ= -W)(u:ℂ):
    (Omega.actualOmega g q qt W u)ᵀ= -(Omega.actualOmega g q qt W u):=by
  ext i j
  have E:W j i= -W i j:=congrArg (fun A:Mat4=>A i j) S
  change Omega.actualOmega g q qt W u j i= -Omega.actualOmega g q qt W u i j
  unfold Omega.actualOmega Omega.rawOmega
  rw [E]
  simp_rw [Omega.wedge_skew q qt i j,mul_neg,integral_neg]
  ring

theorem omega_normalized_cut_bank_gluing(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (S:omegaLeftRight W)(P:omegaPf (omegaConstant g q qt W)=1)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (J:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W v*ᵥchiAction (q v)=qt v)
    (v:ℝ)(V:v∈Ioo (-2*g) (2*g))(c:ℂ):
    let Z:=omegaPhysicalRegular g q qt W v+c • Qwedge (q v) (qt v)
    omegaLeftRight Z∧omegaPf Z=1∧
      Z*ᵥchiAction (q v)=qt v∧Z⁻¹*ᵥq v=chiAction (qt v):=by
  let R:=omegaPhysicalRegular g q qt W v
  let F:=Qwedge (q v) (qt v)
  have A:omegaLeftRight R:=omega_normalized_regular_left_right g G q qt W S Q T M M0 H J v V
  have B:omegaPf R=1:=(omega_physical_regular_pf g G q qt W S.1 Q T M M0 H J v V).trans P
  have C:Fᵀ= -F:=by
    ext i j
    simp [F,Qwedge,vecMulVec]
    ring
  have E:F 0 3=F 1 2:=normalized_wedge_equal _ _ R A.1 (J v V)
  have K:omegaLeftRight (R+c • F):=by
    constructor
    · rw [transpose_add,transpose_smul,A.1,C,smul_neg,neg_add]
    · change R 0 3+c*F 0 3=R 1 2+c*F 1 2
      rw [A.2,E]
  have L:omegaPf (R+c • F)=1:=(normalized_bank_Pf _ _ R A.1 (J v V) c).trans B
  have D:(R+c • F)*ᵥchiAction (q v)=qt v:=by
    rw [add_mulVec,smul_mulVec,normalized_bank_wedge_null _ _ R A.1 (J v V),smul_zero,add_zero]
    exact J v V
  exact ⟨K,L,D,normalized_second_Q_gluing _ _ _ K L D⟩

def omegaPhysicalLower(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4)(v:ℝ):Mat4:=
  omegaPhysicalRegular g q qt W v+(1/2:ℂ) • Qwedge (q v) (qt v)

theorem omega_physical_lower_matrix_limit(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (v:ℝ)(V:v∈Ioo (-2*g) (2*g)):
    Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.lowerBank v e))
      (𝓝[>] 0) (𝓝 (omegaPhysicalLower g q qt W v)):=by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have A:=omega_physical_holder_regular_limit g G q qt W v Q T V M M0 H i j
  have B:=(Omega.actualOmega_jump g G q qt W Q T v V i j).div_const 2
  have L:=A.add B
  have E:omegaPhysicalRegular g q qt W v i j+(q v i*qt v j-qt v i*q v j)/2=
      omegaPhysicalLower g q qt W v i j:=by
    simp [omegaPhysicalLower,Qwedge,vecMulVec,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [E] at L
  apply L.congr
  intro e
  ring

theorem omega_normalized_offcut_gluing_constraints(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (S:omegaLeftRight W)(P:omegaPf (omegaConstant g q qt W)=1)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g))
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖omegaExpDensity q qt y-omegaExpDensity q qt x‖≤M*Real.sqrt |y-x|)
    (J:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W v*ᵥchiAction (q v)=qt v)
    (u:ℂ)(U:Omega.OffCut g (Omega.expCoord u)):
    omegaLeftRight (Omega.actualOmega g q qt W u)∧omegaPf (Omega.actualOmega g q qt W u)=1:=by
  have A:=omega_physical_holder_regular_skew g G q qt W S.1 Q T M M0 H
  exact ⟨⟨omega_actual_skew g q qt W S.1 u,
      omega_actual_entry_equal g q qt W S.2 (omega_wedge_equal_physical g q qt W A J) u⟩,
        (normalized_omega_Pf_constant g G q qt W S.1 Q T M M0 H J u U).trans P⟩

#print axioms omega_normalized_cut_bank_gluing
#print axioms omega_physical_lower_matrix_limit
#print axioms omega_normalized_offcut_gluing_constraints
end AdS5CFT4.Perturbative.QSC.MixedQ
