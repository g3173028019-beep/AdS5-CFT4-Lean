import AdS5CFT4.Perturbative.QSCOmegaPfaffianFubini

/-! The nonlinear quadratic Pfaffian of the original matrix Cauchy
field reduces to one real-cut Cauchy transform of a scalar polarization.
The subtracted principal-value contribution is essential before Fubini. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set
open scoped Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

def omegaField(a b:ℝ)(W:Mat4)(c:ℂ)(F:ℝ→Mat4)(z:ℂ):Mat4:=
  W+c • omegaCauchy a b F z

def omegaPfDensity(a b:ℝ)(W:Mat4)(c:ℂ)(F:ℝ→Mat4)(x:ℝ):ℂ:=
  omegaPol W (F x)+c*omegaDivMoment a b F x

theorem omega_pol_atom(W:Mat4)(F:ℝ→Mat4)(z:ℂ)(x:ℝ):
    omegaPol W (omegaCauchyAtom F z x)=omegaPol W (F x)/(z-(x:ℂ)):=by
  unfold omegaCauchyAtom
  rw [omega_pol_smul,div_eq_mul_inv,mul_comm]

theorem omega_moment_integrable(a b:ℝ)(F:ℝ→Mat4)(z:ℂ)
    (Z:∀x∈Icc a b,z≠(x:ℂ))
    (Q:Integrable (omegaDivPol F) ((cutMeasure a b).prod (cutMeasure a b))):
    Integrable (fun x=>omegaDivMoment a b F x/(z-(x:ℂ))) (cutMeasure a b):=by
  apply (omega_first_integrable a b F z Z Q).integral_prod_left.congr
  filter_upwards with x
  unfold omegaFirst omegaDivMoment
  simp_rw [div_eq_mul_inv,integral_mul_const]

theorem omega_Pf_true_reduction(a b:ℝ)(W:Mat4)(c:ℂ)(F:ℝ→Mat4)(z:ℂ)
    (H:ContinuousOn F (Icc a b))(Z:∀x∈Icc a b,z≠(x:ℂ))
    (P:∀x∈Icc a b,omegaPf (F x)=0)
    (Q:Integrable (omegaDivPol F) ((cutMeasure a b).prod (cutMeasure a b))):
    omegaPf (omegaField a b W c F z)=omegaPf W+
      c*(∫x,omegaPfDensity a b W c F x/(z-(x:ℂ)) ∂cutMeasure a b):=by
  have I:=omega_atom_integrable a b F H z Z
  have X:=omega_pol_integrable _ I W
  simp_rw [omega_pol_atom] at X
  have Y:=omega_moment_integrable a b F z Z Q
  unfold omegaField
  rw [omega_pf_add,omega_pf_smul,omega_pol_smul,omega_pf_actual_inner a b F z H Z P Q]
  have E:omegaPol W (omegaCauchy a b F z)=
    ∫x,omegaPol W (F x)/(z-(x:ℂ)) ∂cutMeasure a b:=by
    unfold omegaCauchy
    rw [←omega_pol_integral _ I]
    simp_rw [omega_pol_atom]
  rw [E]
  have J:(∫x,omegaPfDensity a b W c F x/(z-(x:ℂ)) ∂cutMeasure a b)=
    ∫x,omegaPol W (F x)/(z-(x:ℂ))+c*(omegaDivMoment a b F x/(z-(x:ℂ))) ∂cutMeasure a b:=by
    apply integral_congr_ae
    filter_upwards with x
    unfold omegaPfDensity
    ring
  rw [J,integral_add X (Y.const_mul c),integral_const_mul]
  ring

theorem omega_Pf_constant(a b:ℝ)(W:Mat4)(c:ℂ)(F:ℝ→Mat4)(z:ℂ)
    (H:ContinuousOn F (Icc a b))(Z:∀x∈Icc a b,z≠(x:ℂ))
    (P:∀x∈Icc a b,omegaPf (F x)=0)
    (Q:Integrable (omegaDivPol F) ((cutMeasure a b).prod (cutMeasure a b)))
    (R:∀ᵐx ∂cutMeasure a b,omegaPfDensity a b W c F x=0):
    omegaPf (omegaField a b W c F z)=omegaPf W:=by
  rw [omega_Pf_true_reduction a b W c F z H Z P Q]
  have E:(∫x,omegaPfDensity a b W c F x/(z-(x:ℂ)) ∂cutMeasure a b)=0:=by
    rw [←integral_zero]
    apply integral_congr_ae
    filter_upwards [R] with x X
    rw [X,zero_div]
  rw [E,mul_zero,add_zero]

#print axioms omega_Pf_true_reduction
#print axioms omega_Pf_constant
end AdS5CFT4.Perturbative.QSC.MixedQ
