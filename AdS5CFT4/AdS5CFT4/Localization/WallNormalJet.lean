import Mathlib
import Mathlib.Analysis.Complex.Liouville
/-! Polynomial recursion for every derivative of the actual complex
normal-ordered exponential exp(A z²+B z). The coefficients depend
only on A, so measurability in a variable linear source B is genuine.
A true Cauchy estimate supplies uniform all-order bounds on a small
real-source neighborhood. -/
noncomputable section
open Complex Polynomial Filter Set Metric
namespace AdS5CFT4.Localization.WallGeneralSource

def jetPoly(A:ℂ):ℕ→Polynomial ℂ
| 0=>1
| k+1=>C (2*A)*(jetPoly A k).derivative+X*jetPoly A k

def modeJet(A B:ℂ)(k:ℕ)(t:ℂ):ℂ:=
  (jetPoly A k).eval (2*A*t+B)*Complex.exp (A*t^2+B*t)

theorem modeJet_zero(A B t:ℂ):modeJet A B 0 t=Complex.exp (A*t^2+B*t):=by simp [modeJet,jetPoly]

theorem modeJet_deriv(A B:ℂ)(k:ℕ)(t:ℂ):HasDerivAt (modeJet A B k) (modeJet A B (k+1) t) t:=by
  have H:HasDerivAt (fun z:ℂ↦2*A*z+B) (2*A) t:=by
    simpa using ((hasDerivAt_id' t).const_mul (2*A)).add_const B
  have P:HasDerivAt (fun z:ℂ↦(jetPoly A k).eval (2*A*z+B))
      ((jetPoly A k).derivative.eval (2*A*t+B)*(2*A)) t:=
    by
    simpa only [Function.comp_def] using ((jetPoly A k).hasDerivAt (2*A*t+B)).comp t H
  have E:HasDerivAt (fun z:ℂ↦A*z^2+B*z) (2*A*t+B) t:=by
    convert (((hasDerivAt_id' t).pow 2).const_mul A).add ((hasDerivAt_id' t).const_mul B) using 1
    ring
  have R:=P.mul E.cexp
  have J:modeJet A B (k+1) t=(jetPoly A k).derivative.eval (2*A*t+B)*(2*A)*Complex.exp (A*t^2+B*t)+
      (jetPoly A k).eval (2*A*t+B)*(Complex.exp (A*t^2+B*t)*(2*A*t+B)):=by
    unfold modeJet
    rw [show jetPoly A (k+1)=C (2*A)*(jetPoly A k).derivative+X*jetPoly A k from rfl]
    simp only [eval_add,eval_mul,eval_C,eval_X]
    ring
  rw [J]
  exact R

theorem modeJet_iterated(A B:ℂ)(k:ℕ):
    iteratedDeriv k (fun t:ℂ↦Complex.exp (A*t^2+B*t))=modeJet A B k:=by
  induction k with
  | zero=>funext t;simp [iteratedDeriv_zero,modeJet_zero]
  | succ k ih=>rw [iteratedDeriv_succ,ih];funext t;exact (modeJet_deriv A B k t).deriv

theorem modeJet_contB(A:ℂ)(k:ℕ)(t:ℂ):
    Continuous (fun B:ℂ↦modeJet A B k t):=by
  unfold modeJet
  exact ((jetPoly A k).continuous.comp (continuous_const.add continuous_id)).mul (Complex.continuous_exp.comp (continuous_const.add (continuous_id.mul_const _)))

theorem modeJet_bound(A B:ℂ)(k:ℕ){t:ℂ}(T:‖t‖≤1):
    ‖modeJet A B k t‖≤(k.factorial:ℝ)*Real.exp (4*‖A‖+2*‖B‖):=by
  have D:Differentiable ℂ (fun z:ℂ↦Complex.exp (A*z^2+B*z)):=by fun_prop
  have H:DiffContOnCl ℂ (fun z:ℂ↦Complex.exp (A*z^2+B*z)) (ball t 1):=D.diffContOnCl
  have R(z:ℂ)(Z:z∈sphere t 1):‖Complex.exp (A*z^2+B*z)‖≤Real.exp (4*‖A‖+2*‖B‖):=by
    have Z':‖z-t‖=1:=mem_sphere_iff_norm.mp Z
    have W:‖z‖≤2:=by
      calc ‖z‖=‖(z-t)+t‖:=by rw [sub_add_cancel]
           _≤‖z-t‖+‖t‖:=norm_add_le ..
           _≤2:=by linarith
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc _≤‖A*z^2+B*z‖:=Complex.re_le_norm _
         _≤‖A*z^2‖+‖B*z‖:=norm_add_le ..
         _≤_:=by
          rw [norm_mul,norm_mul,norm_pow]
          nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) W 2) (norm_nonneg A),
            mul_le_mul_of_nonneg_left W (norm_nonneg B)]
  have J:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num:0<(1:ℝ)) H R
  rw [modeJet_iterated A B k] at J
  simpa using J
#print axioms modeJet_deriv
#print axioms modeJet_bound
end AdS5CFT4.Localization.WallGeneralSource
