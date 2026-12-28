import AdS5CFT4.Perturbative.QSCOmegaPfaffianBilinear
import Mathlib.MeasureTheory.Integral.Prod

/-! True two-source integral for a quadratic Pfaffian on the
measured finite short cut, before imposing the gluing condition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set
open scoped Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

abbrev cutMeasure(a b:ℝ):Measure ℝ:=volume.restrict (Icc a b)

def omegaCauchyAtom(F:ℝ→Mat4)(z:ℂ)(x:ℝ):Mat4:=
  ((z-(x:ℂ))⁻¹) • F x

def omegaCauchy(a b:ℝ)(F:ℝ→Mat4)(z:ℂ):Mat4:=
  ∫x,omegaCauchyAtom F z x ∂cutMeasure a b

theorem omega_atom_cont(a b:ℝ)(F:ℝ→Mat4)
    (H:ContinuousOn F (Icc a b))(z:ℂ)(Z:∀x∈Icc a b,z≠(x:ℂ)):
    ContinuousOn (omegaCauchyAtom F z) (Icc a b):=by
  unfold omegaCauchyAtom
  exact ((continuous_const.sub Complex.continuous_ofReal).continuousOn.inv₀
    (fun x X=>sub_ne_zero.mpr (Z x X))).smul H

theorem omega_atom_integrable(a b:ℝ)(F:ℝ→Mat4)
    (H:ContinuousOn F (Icc a b))(z:ℂ)(Z:∀x∈Icc a b,z≠(x:ℂ)):
    Integrable (omegaCauchyAtom F z) (cutMeasure a b):=
  (omega_atom_cont a b F H z Z).integrableOn_Icc

def omegaDouble(F:ℝ→Mat4)(z:ℂ)(p:ℝ×ℝ):ℂ:=
  omegaPol (omegaCauchyAtom F z p.1) (omegaCauchyAtom F z p.2)

theorem omega_double_integrable(a b:ℝ)(F:ℝ→Mat4)
    (H:ContinuousOn F (Icc a b))(z:ℂ)(Z:∀x∈Icc a b,z≠(x:ℂ)):
    Integrable (omegaDouble F z) ((cutMeasure a b).prod (cutMeasure a b)):=by
  have IA:=omega_atom_integrable a b F H z Z
  have I(i j:Fin 4):Integrable (fun x=>omegaCauchyAtom F z x i j) (cutMeasure a b):=
    (omegaEntry i j).integrable_comp IA
  unfold omegaDouble omegaPol
  have J(i j k l:Fin 4):Integrable (fun p:ℝ×ℝ=>
      omegaCauchyAtom F z p.2 i j * omegaCauchyAtom F z p.1 k l)
      ((cutMeasure a b).prod (cutMeasure a b)):=by
    apply ((I k l).mul_prod (I i j)).congr
    filter_upwards with p
    exact mul_comm _ _
  exact ((((((I 0 1).mul_prod (I 2 3)).add (J 0 1 2 3)).sub
    ((I 0 2).mul_prod (I 1 3))).sub (J 0 2 1 3)).add
      ((I 0 3).mul_prod (I 1 2))).add (J 0 3 1 2)

theorem omega_double_actual(a b:ℝ)(F:ℝ→Mat4)
    (H:ContinuousOn F (Icc a b))(z:ℂ)(Z:∀x∈Icc a b,z≠(x:ℂ)):
    (∫p,omegaDouble F z p ∂(cutMeasure a b).prod (cutMeasure a b))=
      2*omegaPf (omegaCauchy a b F z):=by
  have I:=omega_atom_integrable a b F H z Z
  rw [integral_prod _ (omega_double_integrable a b F H z Z)]
  unfold omegaDouble
  simp only
  change (∫x,(∫y,omegaPol (omegaCauchyAtom F z x) (omegaCauchyAtom F z y) ∂cutMeasure a b)
    ∂cutMeasure a b)=_
  simp_rw [omega_pol_integral _ I]
  simp_rw [omega_pol_symm (omegaCauchyAtom F z _)]
  rw [omega_pol_integral _ I]
  exact omega_pol_self _

theorem omega_double_formula(F:ℝ→Mat4)(z:ℂ)(x y:ℝ):
    omegaDouble F z (x,y)=omegaPol (F x) (F y)/(z-x)/(z-y):=by
  unfold omegaDouble omegaCauchyAtom
  rw [omega_pol_smul,omega_pol_symm ((z-(x:ℂ))⁻¹ • F x),omega_pol_smul,
    omega_pol_symm (F y) (F x)]
  simp only [div_eq_mul_inv]
  ring

def omegaDivPol(F:ℝ→Mat4)(p:ℝ×ℝ):ℂ:=
  omegaPol (F p.1) (F p.2)/((p.1:ℂ)-(p.2:ℂ))

theorem omega_divpol_swap(F:ℝ→Mat4)(x y:ℝ):
    omegaDivPol F (y,x)= -omegaDivPol F (x,y):=by
  unfold omegaDivPol
  dsimp
  rw [omega_pol_symm (F y) (F x),←neg_sub (x:ℂ) (y:ℂ),div_neg]

def omegaFirst(F:ℝ→Mat4)(z:ℂ)(p:ℝ×ℝ):ℂ:=omegaDivPol F p/(z-(p.1:ℂ))
def omegaSecond(F:ℝ→Mat4)(z:ℂ)(p:ℝ×ℝ):ℂ:=omegaDivPol F p/(z-(p.2:ℂ))

theorem omega_second_swap(F:ℝ→Mat4)(z:ℂ)(p:ℝ×ℝ):
    omegaSecond F z p= -omegaFirst F z p.swap:=by
  rcases p with ⟨x,y⟩
  unfold omegaSecond omegaFirst
  dsimp only [Prod.swap]
  rw [omega_divpol_swap]
  ring

theorem omega_partial_fraction(F:ℝ→Mat4)(z:ℂ)(x y:ℝ)
    (X:z≠(x:ℂ))(Y:z≠(y:ℂ))(P:omegaPf (F x)=0):
    omegaDouble F z (x,y)=omegaFirst F z (x,y)-omegaSecond F z (x,y):=by
  by_cases E:x=y
  · subst y
    rw [omega_double_formula,omega_pol_self,P]
    simp [omegaFirst,omegaSecond]
  · rw [omega_double_formula]
    unfold omegaFirst omegaSecond omegaDivPol
    dsimp
    have N:(x:ℂ)-(y:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast E)
    field_simp [sub_ne_zero.mpr X,sub_ne_zero.mpr Y,N]
    ring

#print axioms omega_double_actual
#print axioms omega_partial_fraction
end AdS5CFT4.Perturbative.QSC.MixedQ
