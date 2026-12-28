import AdS5CFT4.Perturbative.QSCOmegaPhysicalEndpoints

/-! At a coalescing-bank endpoint the true complex Cauchy
integral itself (not just its symmetric mean) converges
from either vertical bank to the same ordinary L1 integral.
The source vanishes with square-root rate there. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_endpoint_cauchy_bound(F:ℝ→Mat4)(x y e M:ℝ)(Z:F x=0)(M0:0≤M)
    (H:‖F y-F x‖≤M*Real.sqrt |y-x|):
    ‖omegaCauchyAtom F ((x:ℂ)+I*(e:ℂ)) y‖≤M*omegaHalfSing (y-x):=by
  by_cases J:y=x
  · subst y
    simp [omegaCauchyAtom,Z,omegaHalfSing]
  · have D:0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr J)
    have T:0 < Real.sqrt |y-x| := Real.sqrt_pos.mpr D
    have B:|y-x|≤‖(x:ℂ)+I*(e:ℂ)-(y:ℂ)‖:=by
      rw [abs_sub_comm]
      convert Complex.abs_re_le_norm ((x:ℂ)+I*(e:ℂ)-(y:ℂ)) using 1
      simp [Complex.add_re,Complex.mul_re,Complex.sub_re]
    have H0:‖F y‖≤M*Real.sqrt |y-x|:=by simpa only [Z,sub_zero] using H
    unfold omegaCauchyAtom
    rw [norm_smul,norm_inv]
    calc
      _≤|y-x|⁻¹*(M*Real.sqrt |y-x|):=
        mul_le_mul (inv_anti₀ D B) H0 (norm_nonneg _) (inv_nonneg.mpr D.le)
      _=M*omegaHalfSing (y-x):=by
        unfold omegaHalfSing
        field_simp [D.ne',T.ne']
        nlinarith [Real.sq_sqrt D.le]

theorem omega_endpoint_atom_meas(a b:ℝ)(F:ℝ→Mat4)(C : ContinuousOn F (Icc a b))(z:ℂ):
    AEStronglyMeasurable (omegaCauchyAtom F z) (cutMeasure a b):=by
  have A:AEStronglyMeasurable (fun y:ℝ=>(z-(y:ℂ))⁻¹) (cutMeasure a b):=
    (measurable_const.sub Complex.continuous_ofReal.measurable).inv.aestronglyMeasurable
  have B:AEStronglyMeasurable F (cutMeasure a b):=C.aestronglyMeasurable measurableSet_Icc
  exact A.smul B

theorem omega_endpoint_atom_limit(F:ℝ→Mat4)(x y:ℝ)(Y:y≠x)(Z:F x=0):
    Tendsto (fun e:ℝ=>omegaCauchyAtom F ((x:ℂ)+I*(e:ℂ)) y) (𝓝 0)
      (𝓝 (omegaSubPV F x y)):=by
  have K:ContinuousAt (fun e:ℝ=>(x:ℂ)+I*(e:ℂ)-(y:ℂ)) 0:=by fun_prop
  have L:ContinuousAt (fun e:ℝ=>((x:ℂ)+I*(e:ℂ)-(y:ℂ))⁻¹) 0:=
    K.inv₀ (by simp;exact sub_ne_zero.mpr (by exact_mod_cast (Ne.symm Y)))
  have J:ContinuousAt (fun e:ℝ=>omegaCauchyAtom F ((x:ℂ)+I*(e:ℂ)) y) 0:=
    L.smul continuousAt_const
  have E:omegaCauchyAtom F ((x:ℂ)+I*((0:ℝ):ℂ)) y=omegaSubPV F x y:=by
    simp [omegaCauchyAtom,omegaSubPV,Z]
  rw [←E]
  exact J.tendsto

#print axioms omega_endpoint_cauchy_bound
#print axioms omega_endpoint_atom_limit
end AdS5CFT4.Perturbative.QSC.MixedQ
