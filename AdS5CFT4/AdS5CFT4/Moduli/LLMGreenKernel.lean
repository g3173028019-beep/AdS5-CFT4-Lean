import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! LLM 1/2-BPS IIB ansatz: the crucial linear scalar z satisfies
Δ₂z + z_yy − z_y/y = 0 on y>0. The actual positive Poisson
density for a boundary point, not an arbitrary harmonic function.
u,v denote displacements from the source on the LLM plane. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Set
def den(u v y:ℝ):ℝ:=u^2+v^2+y^2
def green(u v y:ℝ):ℝ:=y^2/(π*(den u v y)^2)
theorem den_pos(u v:ℝ){y:ℝ}(hy:0<y):0<den u v y:=by unfold den; positivity
theorem green_pos(u v:ℝ){y:ℝ}(hy:0<y):0<green u v y:=by unfold green;positivity [den_pos u v hy]
def shift (x p t:ℝ):ℝ:=x+p*t
def dden(u v y a b c:ℝ):ℝ:=2*(u*a+v*b+y*c)
def ddens(a b c:ℝ):ℝ:=2*(a^2+b^2+c^2)
def dK(u v y a b c:ℝ):ℝ:=1/π*(2*y*c/(den u v y)^2-2*y^2*dden u v y a b c/(den u v y)^3)
def ddK(u v y a b c:ℝ):ℝ:=1/π*(2*c^2/(den u v y)^2-
    8*y*c*dden u v y a b c/(den u v y)^3-2*y^2*ddens a b c/(den u v y)^3+
    6*y^2*(dden u v y a b c)^2/(den u v y)^4)
theorem shiftJet(x a t:ℝ):HasDerivAt (shift x a) a t:=by
  unfold shift; simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul a).const_add x
theorem denJet(u v y a b c t:ℝ):
    HasDerivAt (fun s↦den (shift u a s) (shift v b s) (shift y c s))
      (dden (shift u a t) (shift v b t) (shift y c t) a b c) t:=by
  apply ((((shiftJet u a t).fun_pow 2).fun_add ((shiftJet v b t).fun_pow 2)).fun_add
    ((shiftJet y c t).fun_pow 2)).congr_deriv;unfold dden;ring
theorem ddenJet(u v y a b c t:ℝ):
    HasDerivAt (fun s↦dden (shift u a s) (shift v b s) (shift y c s) a b c)
      (ddens a b c) t:=by
  apply ((((shiftJet u a t).mul_const a).fun_add ((shiftJet v b t).mul_const b)).fun_add
    ((shiftJet y c t).mul_const c)).const_mul 2 |>.congr_deriv
  unfold ddens;ring
theorem firstJet(u v y a b c t:ℝ)(hy:0<shift y c t):
    HasDerivAt (fun s↦green (shift u a s) (shift v b s) (shift y c s))
      (dK (shift u a t) (shift v b t) (shift y c t) a b c) t :=by
  have nz:den (shift u a t) (shift v b t) (shift y c t)≠0:=(den_pos _ _ hy).ne'
  have h:=((shiftJet y c t).fun_pow 2).div (((denJet u v y a b c t).fun_pow 2).const_mul π) (mul_ne_zero pi_ne_zero (pow_ne_zero 2 nz))
  apply h.congr_deriv;unfold dK;norm_num;field_simp <;> ring
theorem secondJet(u v y a b c t:ℝ)(hy:0<shift y c t):
    HasDerivAt (fun s↦dK (shift u a s) (shift v b s) (shift y c s) a b c)
      (ddK (shift u a t) (shift v b t) (shift y c t) a b c) t :=by
  have z:den (shift u a t) (shift v b t) (shift y c t)≠0:=(den_pos _ _ hy).ne'
  have h:=denJet u v y a b c t;have ky:=shiftJet y c t
  have one:=((ky.const_mul 2).mul_const c).div (h.fun_pow 2) (pow_ne_zero 2 z)
  have two:=(((ky.fun_pow 2).const_mul 2).fun_mul (ddenJet u v y a b c t)).div (h.fun_pow 3) (pow_ne_zero 3 z)
  apply ((one.fun_sub two).const_mul (1/π)).congr_deriv;unfold ddK;norm_num;field_simp <;> ring
/-- Actual second directional derivatives and drift of the boundary
Poisson kernel satisfy the full original LLM half-space PDE. -/
theorem physical_PDE (u v:ℝ){y:ℝ}(hy:0<y):
    ddK u v y 1 0 0+ddK u v y 0 1 0+ddK u v y 0 0 1-dK u v y 0 0 1/y=0 :=by
  have z:den u v y≠0:=(den_pos u v hy).ne'
  unfold ddK dK dden ddens;field_simp;unfold den;ring

#print axioms secondJet
#print axioms physical_PDE
end AdS5CFT4.Moduli.LLM
