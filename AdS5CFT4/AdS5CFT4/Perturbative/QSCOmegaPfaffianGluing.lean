import AdS5CFT4.Perturbative.QSCOmegaPfaffianPV
import AdS5CFT4.Perturbative.QSCOmegaPhysicalCharge

/-! Actual Qω short-cut spectral field: if its physical nonlinear
Q/dual-Q gluing holds on the interior cut, the unit Pfaffian everywhere
off cut is reduced to the single constant limiting matrix normalization.
The regularity and constant zero-mode hypotheses are explicit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set
open scoped Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

theorem omega_Pf_from_gluing(a b:ℝ)(W:Mat4)(c:ℂ)(F:ℝ→Mat4)(z:ℂ)
    (S:Wᵀ= -W)(H:ContinuousOn F (Icc a b))(Z:∀x∈Icc a b,z≠(x:ℂ))
    (B:Integrable (omegaDivPol F) ((cutMeasure a b).prod (cutMeasure a b)))
    (p r qt:ℝ→Vec4)(C:ℝ→Mat4)
    (J:∀x∈Icc a b,F x= -(Qwedge (downQ (r x) (C x)) (qt x)))
    (D:∀x∈Ioo a b,det (C x)≠0)
    (Q:∀x∈Ioo a b,r x⬝ᵥp x=0)
    (R:∀x∈Ioo a b,Integrable (omegaSubPV F x) (cutMeasure a b))
    (G:∀x∈Ioo a b,omegaRegular a b W c F x*ᵥupQ (p x) (C x)=qt x):
    omegaPf (omegaField a b W c F z)=omegaPf W:=by
  have P:∀x∈Icc a b,omegaPf (F x)=0:=by
    intro x X
    rw [J x X,omega_negative_wedge_pf]
  have K:∀x∈Icc a b,(F x)ᵀ= -(F x):=by
    intro x X
    rw [J x X]
    exact omega_negative_wedge_skew _ _
  apply omega_Pf_constant a b W c F z H Z P B
  change ∀ᵐx ∂volume.restrict (Icc a b),omegaPfDensity a b W c F x=0
  rw [←restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo a b) measurableSet_Ioo] with x X
  exact physical_omega_Pf_density a b W c F x S K (Ioo_subset_Icc_self X) (R x X)
    (p x) (r x) (qt x) (C x) (D x X) (Q x X) (J x (Ioo_subset_Icc_self X)) (G x X)

def omegaExpDensity(q qt:ℝ→Vec4)(y:ℝ):Mat4:=
  -(Qwedge (q (Real.log y/(2*Real.pi))) (qt (Real.log y/(2*Real.pi))))

theorem omega_exp_entry(q qt:ℝ→Vec4)(i j:Fin 4)(y:ℝ):
    omegaExpDensity q qt y i j=Omega.densityInExp (Omega.cutWedge q qt i j) y:=by
  simp [omegaExpDensity,Qwedge,vecMulVec,Omega.densityInExp,Omega.cutWedge]

theorem omega_exp_cont(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)
    (Q:∀i,ContinuousOn (fun v=>q v i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun v=>qt v i) (Omega.rapiditySegment g)):
    ContinuousOn (omegaExpDensity q qt) (Omega.cutSegment g):=by
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  simp_rw [omega_exp_entry]
  exact Omega.expDensity_continuous g G _ (Omega.cutWedge_cont g q qt Q T i j)

def omegaConstant(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4):Mat4:=W+Omega.momentMatrix g q qt

theorem omega_constant_skew(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4)(S:Wᵀ= -W):
    (omegaConstant g q qt W)ᵀ= -(omegaConstant g q qt W):=by
  unfold omegaConstant
  rw [transpose_add,S,Omega.moment_skew,neg_add]

theorem omega_actual_field(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)
    (Q:∀i,ContinuousOn (fun v=>q v i) (Omega.rapiditySegment g))
    (T:∀i,ContinuousOn (fun v=>qt v i) (Omega.rapiditySegment g))
    (u:ℂ)(U:Omega.OffCut g (Omega.expCoord u)):
    Omega.actualOmega g q qt W u=
      omegaField (Omega.cutLo g) (Omega.cutHi g) (omegaConstant g q qt W)
        (I/(2*Real.pi)) (omegaExpDensity q qt) (Omega.expCoord u):=by
  have H:=omega_exp_cont g G q qt Q T
  have J:=omega_atom_integrable (Omega.cutLo g) (Omega.cutHi g) _ H _ U
  ext i j
  rw [Omega.actualOmega,Omega.actual_omega_cauchy g G _ (Omega.cutWedge_cont g q qt Q T i j) u U]
  unfold omegaField omegaCauchy omegaConstant
  change Omega.sourceMoment g (Omega.cutWedge q qt i j)+
      I/(2*Real.pi)*Omega.cauchy g (Omega.cutWedge q qt i j) (Omega.expCoord u)+W i j=
    W i j+Omega.momentMatrix g q qt i j+
      I/(2*Real.pi)*(∫x,omegaCauchyAtom (omegaExpDensity q qt) (Omega.expCoord u) x
        ∂cutMeasure (Omega.cutLo g) (Omega.cutHi g)) i j
  rw [omega_integral_entry _ J]
  unfold omegaCauchyAtom Omega.cauchy Omega.momentMatrix
  simp only [Matrix.smul_apply,smul_eq_mul,omega_exp_entry,div_eq_mul_inv]
  simp_rw [mul_comm ((Omega.expCoord u-(↑(_):ℂ))⁻¹)]
  unfold Omega.cutSegment cutMeasure
  ring

#print axioms omega_Pf_from_gluing
#print axioms omega_actual_field
end AdS5CFT4.Perturbative.QSC.MixedQ
