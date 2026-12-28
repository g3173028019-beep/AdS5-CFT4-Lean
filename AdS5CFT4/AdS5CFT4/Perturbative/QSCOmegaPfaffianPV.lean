import AdS5CFT4.Perturbative.QSCOmegaPfaffianReduction
import AdS5CFT4.Perturbative.QSCOmegaPVPhysical

/-! The scalar Pfaffian density is precisely the polarization with
the *actual half-sum* principal-value matrix on the short cut.
In particular its logarithmic endpoint term cancels from this
polarization because the Q wedge is decomposable, not because
the underlying matrix PV omits the constant-source logarithm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set
open scoped Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

def omegaSubPV(F:ℝ→Mat4)(x y:ℝ):Mat4:=
  (((x:ℂ)-(y:ℂ))⁻¹) • (F y-F x)

def omegaRegular(a b:ℝ)(W:Mat4)(c:ℂ)(F:ℝ→Mat4)(x:ℝ):Mat4:=
  W+c • ((∫y,omegaSubPV F x y ∂cutMeasure a b)+(Omega.PVlog a b x:ℂ) • F x)

theorem omega_pol_pv_atom(F:ℝ→Mat4)(x y:ℝ)(P:omegaPf (F x)=0):
    omegaPol (F x) (omegaSubPV F x y)=omegaDivPol F (x,y):=by
  unfold omegaSubPV omegaDivPol
  dsimp
  rw [omega_pol_smul,omega_pol_sub,omega_pol_self,P,mul_zero,sub_zero,div_eq_mul_inv,mul_comm]

theorem omega_Pf_regular_density(a b:ℝ)(W:Mat4)(c:ℂ)(F:ℝ→Mat4)(x:ℝ)
    (P:omegaPf (F x)=0)(R:Integrable (omegaSubPV F x) (cutMeasure a b)):
    omegaPol (omegaRegular a b W c F x) (F x)=omegaPfDensity a b W c F x:=by
  rw [omega_pol_symm (omegaRegular a b W c F x) (F x)]
  unfold omegaRegular omegaPfDensity omegaDivMoment
  rw [omega_pol_add,omega_pol_smul,omega_pol_add,omega_pol_smul,omega_pol_self,P,
    mul_zero,mul_zero,add_zero,←omega_pol_integral _ R]
  simp_rw [omega_pol_pv_atom F x _ P]
  rw [omega_pol_symm (F x) W]

theorem omega_sub_pv_skew(F:ℝ→Mat4)(x y:ℝ)
    (X:(F x)ᵀ= -(F x))(Y:(F y)ᵀ= -(F y)):
    (omegaSubPV F x y)ᵀ= -(omegaSubPV F x y):=by
  rw [omegaSubPV,transpose_smul,transpose_sub,X,Y]
  have E:-F y- -F x= -(F y-F x):=by abel
  rw [E,smul_neg]

theorem omega_pv_integral_skew(a b:ℝ)(F:ℝ→Mat4)(x:ℝ)
    (X:∀y∈Icc a b,(F y)ᵀ= -(F y))(XX:x∈Icc a b)
    (R:Integrable (omegaSubPV F x) (cutMeasure a b)):
    (∫y,omegaSubPV F x y ∂cutMeasure a b)ᵀ=
      -(∫y,omegaSubPV F x y ∂cutMeasure a b):=by
  ext i j
  change (∫y,omegaSubPV F x y ∂cutMeasure a b) j i=
    -(∫y,omegaSubPV F x y ∂cutMeasure a b) i j
  rw [omega_integral_entry _ R,omega_integral_entry _ R,←integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with y Y
  exact congrArg (fun M:Mat4=>M i j) (omega_sub_pv_skew F x y (X x XX) (X y Y))

theorem omega_regular_skew(a b:ℝ)(W:Mat4)(c:ℂ)(F:ℝ→Mat4)(x:ℝ)
    (S:Wᵀ= -W)(X:∀y∈Icc a b,(F y)ᵀ= -(F y))(XX:x∈Icc a b)
    (R:Integrable (omegaSubPV F x) (cutMeasure a b)):
    (omegaRegular a b W c F x)ᵀ= -(omegaRegular a b W c F x):=by
  unfold omegaRegular
  rw [transpose_add,transpose_smul,transpose_add,transpose_smul,S,
    omega_pv_integral_skew a b F x X XX R,X x XX,smul_neg,←neg_add,smul_neg,←neg_add]

theorem omega_negative_wedge_skew(q qt:Vec4):(-(Qwedge q qt))ᵀ= -(-(Qwedge q qt)):=by
  ext i j
  simp [Qwedge,vecMulVec]
  ring

theorem omega_negative_wedge_pf(q qt:Vec4):omegaPf (-(Qwedge q qt))=0:=by
  have H:-(Qwedge q qt)=(-1:ℂ) • Qwedge q qt:=by simp
  rw [H,omega_pf_smul,omega_pf_wedge,mul_zero]

theorem physical_omega_Pf_density(a b:ℝ)(W:Mat4)(c:ℂ)(F:ℝ→Mat4)(x:ℝ)
    (S:Wᵀ= -W)(X:∀y∈Icc a b,(F y)ᵀ= -(F y))(XX:x∈Icc a b)
    (R:Integrable (omegaSubPV F x) (cutMeasure a b))
    (p r qt:Vec4)(C:Mat4)(D:det C≠0)(Q:r⬝ᵥp=0)
    (J:F x= -(Qwedge (downQ r C) qt))
    (G:omegaRegular a b W c F x*ᵥupQ p C=qt):
    omegaPfDensity a b W c F x=0:=by
  rw [←omega_Pf_regular_density a b W c F x (J ▸ omega_negative_wedge_pf _ _) R]
  have K:=omega_regular_skew a b W c F x S X XX R
  have E:omegaPol (omegaRegular a b W c F x) (F x)=
      -(omegaPol (omegaRegular a b W c F x) (Qwedge (downQ r C) qt)):=by
    rw [J]
    exact (omegaPolLin _).map_neg _
  rw [E,←G,omega_pol_wedge_gluing _ K,actual_Q_pairing p r C D,Q]
  simp

#print axioms omega_Pf_regular_density
#print axioms physical_omega_Pf_density
end AdS5CFT4.Perturbative.QSC.MixedQ
