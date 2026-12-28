import AdS5CFT4.Perturbative.QSCOmegaPfaffianLocal
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Matrix.Normed

/-! Actual continuous bilinear polarization of the four-dimensional
omega Pfaffian, in the elementwise finite-dimensional matrix norm.
The integration map below acts on the same matrix indices used by
the physical cut jump, not on a new coordinate proxy. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

theorem omega_pol_symm(W F:Mat4):omegaPol W F=omegaPol F W:=by
  unfold omegaPol
  ring

theorem omega_pol_self(W:Mat4):omegaPol W W=2*omegaPf W:=by
  unfold omegaPol omegaPf
  ring

theorem omega_pf_smul(c:ℂ)(W:Mat4):omegaPf (c • W)=c^2*omegaPf W:=by
  simp [omegaPf,Matrix.smul_apply,smul_eq_mul]
  ring

def omegaPolLin(W:Mat4):Mat4→ₗ[ℂ]ℂ where
  toFun:=omegaPol W
  map_add' F G:=by
    simp [omegaPol]
    ring
  map_smul' c F:=by
    simp [omegaPol,Matrix.smul_apply,smul_eq_mul]
    ring

def omegaPolCLM(W:Mat4):Mat4→L[ℂ]ℂ:=
  LinearMap.toContinuousLinearMap (omegaPolLin W)

@[simp] theorem omegaPolCLM_apply(W F:Mat4):omegaPolCLM W F=omegaPol W F:=rfl

theorem omega_pol_add(W F G:Mat4):omegaPol W (F+G)=omegaPol W F+omegaPol W G:=
  (omegaPolLin W).map_add F G

theorem omega_pol_sub(W F G:Mat4):omegaPol W (F-G)=omegaPol W F-omegaPol W G:=
  (omegaPolLin W).map_sub F G

theorem omega_pol_smul(W F:Mat4)(c:ℂ):omegaPol W (c • F)=c*omegaPol W F:=
  (omegaPolLin W).map_smul c F

theorem omega_pol_cont:Continuous (fun p:Mat4×Mat4=>omegaPol p.1 p.2):=by
  unfold omegaPol
  fun_prop

theorem omega_pol_integral {α:Type*}[MeasurableSpace α]{μ:Measure α}
    (F:α→Mat4)(I:Integrable F μ)(W:Mat4):
    (∫x,omegaPol W (F x) ∂μ)=omegaPol W (∫x,F x ∂μ):=
  (omegaPolCLM W).integral_comp_comm I

theorem omega_pol_integrable {α:Type*}[MeasurableSpace α]{μ:Measure α}
    (F:α→Mat4)(I:Integrable F μ)(W:Mat4):
    Integrable (fun x=>omegaPol W (F x)) μ:=
  (omegaPolCLM W).integrable_comp I

def omegaEntry(i j:Fin 4):Mat4→L[ℂ]ℂ:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun W=>W i j
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }

theorem omega_integral_entry {α:Type*}[MeasurableSpace α]{μ:Measure α}
    (F:α→Mat4)(I:Integrable F μ)(i j:Fin 4):
    (∫x,F x ∂μ) i j=∫x,F x i j ∂μ:=
  ((omegaEntry i j).integral_comp_comm I).symm

#print axioms omega_pol_integral
#print axioms omega_integral_entry
end AdS5CFT4.Perturbative.QSC.MixedQ
