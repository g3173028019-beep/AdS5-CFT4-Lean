import Mathlib
/-! Actual circular-boundary AdS₂ conformal disk quadratic
Neumann-to-Robin modes. Source BG-T arXiv:1712.06874
Eq.(4.15–17),(4.25). The physical boundary perturbation by
Y6 supplies κ at quadratic order, not a derived all-loop κ(ζ).
Both real angular sine/cosine modes decay into the conformal
disk and their action is integrated before the Gaussian factor. -/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.OrdinaryLine.Robin

def trig(b:Bool)(n:ℕ)(t:ℝ):ℝ:=if b then sin (n*t) else cos (n*t)
def sign(b:Bool):ℝ:=if b then 1 else -1
def mode(b:Bool)(n:ℕ)(A z t:ℝ):ℝ:=A*exp (-(n:ℝ)*z)*trig b n t

theorem modeZ(b:Bool)(n:ℕ)(A z t:ℝ):
    HasDerivAt (fun s=>mode b n A s t) (-(n:ℝ)*mode b n A z t) z:=by
  unfold mode
  convert ((((hasDerivAt_id' z).const_mul (-(n:ℝ))).exp.const_mul A).mul_const (trig b n t)) using 1
  ring

theorem modeT(b:Bool)(n:ℕ)(A z t:ℝ):
    HasDerivAt (fun s=>mode b n A z s) (sign b*(n:ℝ)*mode (!b) n A z t) t:=by
  cases b
  · unfold mode trig sign
    simp only [Bool.false_eq_true,if_false,Bool.not_false,if_true]
    convert (((hasDerivAt_id' t).const_mul (n:ℝ)).cos.const_mul (A*exp (-(n:ℝ)*z))) using 1
    ring
  · unfold mode trig sign
    simp only [if_true,Bool.not_true,Bool.false_eq_true,if_false]
    convert (((hasDerivAt_id' t).const_mul (n:ℝ)).sin.const_mul (A*exp (-(n:ℝ)*z))) using 1
    ring

theorem harmonic(b:Bool)(n:ℕ)(A z t:ℝ):
    deriv (fun s=>deriv (fun u=>mode b n A u t) s) z+
      deriv (fun s=>deriv (fun u=>mode b n A z u) s) t=0:=by
  simp_rw [(modeZ b n A _ t).deriv,(modeT b n A z _).deriv]
  rw [((modeZ b n A z t).const_mul (-(n:ℝ))).deriv,
    ((modeT (!b) n A z t).const_mul (sign b*(n:ℝ))).deriv,Bool.not_not]
  cases b <;> simp [sign] <;> ring

theorem actual_Robin(b:Bool)(n:ℕ)(A κ t:ℝ):
    -deriv (fun z=>mode b n A z t) 0+κ*mode b n A 0 t=((n:ℝ)+κ)*A*trig b n t:=by
  rw [(modeZ b n A 0 t).deriv]
  simp [mode]
  ring

def density(b:Bool)(n:ℕ)(A z t:ℝ):ℝ:=
  (deriv (fun s=>mode b n A s t) z)^2+(deriv (fun s=>mode b n A z s) t)^2

theorem density_exact(b:Bool)(n:ℕ)(A z t:ℝ):
    density b n A z t=(n:ℝ)^2*A^2*exp (-2*(n:ℝ)*z):=by
  rw [density,(modeZ b n A z t).deriv,(modeT b n A z t).deriv]
  have E:trig b n t^2+trig (!b) n t^2=1:=by
    cases b <;> simp [trig,sin_sq_add_cos_sq,cos_sq_add_sin_sq]
  calc _=(n:ℝ)^2*A^2*(exp (-(n:ℝ)*z))^2*(trig b n t^2+trig (!b) n t^2):=by
        cases b <;> simp only [sign,mode,Bool.false_eq_true,if_false,if_true,neg_sq,Bool.not_false,Bool.not_true] <;>ring
       _=_:=by rw [E,mul_one,show exp (-(n:ℝ)*z)^2=exp (-2*(n:ℝ)*z) by rw [pow_two,←exp_add];congr 1;ring]

theorem trig_integral(b:Bool){n:ℕ}(N:0<n):
    (∫t in (0:ℝ)..2*π,trig b n t^2)=π:=by
  have H:(0:ℝ)<n:=by exact_mod_cast N
  have Q:sin ((n:ℝ)*(2*π))=0:=by
    rw [show (n:ℝ)*(2*π)=((2*n:ℕ):ℝ)*π by push_cast;ring,sin_nat_mul_pi]
  cases b
  · unfold trig
    simp only [Bool.false_eq_true,if_false]
    rw [intervalIntegral.integral_comp_mul_left (f:=fun t:ℝ=>cos t^2) H.ne',
      integral_cos_sq,mul_zero,sin_zero,cos_zero,Q]
    simp only [mul_zero,zero_add,sub_zero,zero_mul,smul_eq_mul]
    field_simp [H.ne']
    <;>ring
  · unfold trig
    simp only [if_true]
    rw [intervalIntegral.integral_comp_mul_left (f:=fun t:ℝ=>sin t^2) H.ne',
      integral_sin_sq,mul_zero,sin_zero,cos_zero,Q]
    simp only [mul_zero,zero_add,sub_zero,zero_mul,smul_eq_mul]
    field_simp [H.ne']
    <;>ring

def bulkAction(b:Bool)(n:ℕ)(T A:ℝ):ℝ:=T/2*
  ∫z in Ioi (0:ℝ),∫t in (0:ℝ)..2*π,density b n A z t
def boundaryAction(b:Bool)(n:ℕ)(T κ A:ℝ):ℝ:=T*κ/2*
  ∫t in (0:ℝ)..2*π,mode b n A 0 t^2

theorem actual_bulk_action(b:Bool){n:ℕ}(N:0<n)(T A:ℝ):
    bulkAction b n T A=T*π*(n:ℝ)*A^2/2:=by
  have H:(0:ℝ)<n:=by exact_mod_cast N
  unfold bulkAction
  simp_rw [density_exact,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  simp_rw [show ∀z:ℝ,2*π*((n:ℝ)^2*A^2*exp (-2*(n:ℝ)*z))=
    (2*π*(n:ℝ)^2*A^2)*exp ((-2*(n:ℝ))*z) by intro;ring]
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith: -2*(n:ℝ)<0)]
  simp only [mul_zero,exp_zero]
  field_simp [H.ne']
  <;>ring

theorem actual_boundary_action(b:Bool){n:ℕ}(N:0<n)(T κ A:ℝ):
    boundaryAction b n T κ A=T*π*κ*A^2/2:=by
  unfold boundaryAction
  simp_rw [show ∀t:ℝ,mode b n A 0 t^2=A^2*trig b n t^2 by intro;unfold mode;simp;ring]
  rw [intervalIntegral.integral_const_mul,trig_integral b N]
  ring

theorem complete_action(b:Bool){n:ℕ}(N:0<n)(T κ A:ℝ):
    bulkAction b n T A+boundaryAction b n T κ A=T*π*((n:ℝ)+κ)*A^2/2:=by
  rw [actual_bulk_action b N,actual_boundary_action b N];ring

#print axioms harmonic
#print axioms actual_Robin
#print axioms complete_action
end AdS5CFT4.Localization.OrdinaryLine.Robin
