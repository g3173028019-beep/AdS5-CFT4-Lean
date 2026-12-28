import AdS5CFT4.Perturbative.QSCOmegaRHCompleteness
import Mathlib.Analysis.Complex.Periodic

/-! Actual i-periodic rapidity fields descend to the punctured
exponential cylinder, with genuine pointwise holomorphy even
across the principal-log chart seam (away from the physical cut).
This is precisely the same exp(2πu) used in the measured kernel. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def expLift(z:ℂ):ℂ:=Complex.log z/(2*Real.pi)
def expDescend(f:ℂ→ℂ)(z:ℂ):ℂ:=f (expLift z)

theorem exp_lift_inverse(z:ℂ)(Z:z≠0):expCoord (expLift z)=z:=by
  unfold expCoord expLift
  rw [show 2*(Real.pi:ℂ)*(Complex.log z/(2*Real.pi))=Complex.log z by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],Complex.exp_log Z]

theorem exp_fiber_integer(u v:ℂ)(H:expCoord u=expCoord v):∃n:ℤ,u=v+(n:ℂ)*I:=by
  unfold expCoord at H
  obtain ⟨n,E⟩:=Complex.exp_eq_exp_iff_exists_int.mp H
  refine ⟨n,?_⟩
  apply mul_left_cancel₀ (show (2*(Real.pi:ℂ))≠0 by positivity)
  linear_combination E

theorem exp_descend_actual(f:ℂ→ℂ)(P:Function.Periodic f I)(u:ℂ):
    expDescend f (expCoord u)=f u:=by
  obtain ⟨n,E⟩:=exp_fiber_integer (expLift (expCoord u)) u
    (exp_lift_inverse _ (Complex.exp_ne_zero _))
  unfold expDescend
  rw [E]
  exact P.int_mul n u

def rotatedRapidity(f:ℂ→ℂ)(v:ℂ):ℂ:=f (I*v)

theorem rotated_period(f:ℂ→ℂ)(P:Function.Periodic f I):
    Function.Periodic (rotatedRapidity f) (1:ℂ):=by
  intro v
  unfold rotatedRapidity
  rw [mul_add,mul_one,P]

theorem rotated_qParam(v:ℂ):Function.Periodic.qParam 1 v=expCoord (I*v):=by
  unfold Function.Periodic.qParam expCoord
  congr 1
  push_cast
  ring

theorem rotated_invQParam(z:ℂ):I*Function.Periodic.invQParam 1 z=expLift z:=by
  unfold Function.Periodic.invQParam expLift
  simp only [Complex.ofReal_one]
  field_simp [I_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem exp_descend_diff(f:ℂ→ℂ)(P:Function.Periodic f I)(u:ℂ)
    (H:DifferentiableAt ℂ f u):
    DifferentiableAt ℂ (expDescend f) (expCoord u):=by
  let v:=u/I
  have E:I*v=u:=by unfold v;field_simp [I_ne_zero]
  have K:DifferentiableAt ℂ (rotatedRapidity f) v:=by
    unfold rotatedRapidity
    apply DifferentiableAt.comp
    · rwa [E]
    · fun_prop
  have A:=Function.Periodic.differentiableAt_cuspFunction (show (1:ℝ)≠0 by norm_num)
    (rotated_period f P) K
  rw [rotated_qParam,E] at A
  apply A.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds (Complex.exp_ne_zero _)] with z Z
  rw [Function.Periodic.cuspFunction_eq_of_ne_zero _ _ Z,rotatedRapidity,rotated_invQParam,expDescend]

theorem exp_descend_offcut_diff(g:ℝ)(f:ℂ→ℂ)(P:Function.Periodic f I)
    (D:∀u,OffCut g (expCoord u)→DifferentiableAt ℂ f u)(z:ℂ)(Z:z≠0)(O:OffCut g z):
    DifferentiableAt ℂ (expDescend f) z:=by
  have H:OffCut g (expCoord (expLift z)):=by rwa [exp_lift_inverse z Z]
  have B:=exp_descend_diff f P (expLift z) (D _ H)
  rwa [exp_lift_inverse z Z] at B

#print axioms exp_descend_actual
#print axioms exp_descend_offcut_diff
end AdS5CFT4.Perturbative.QSC.Omega
