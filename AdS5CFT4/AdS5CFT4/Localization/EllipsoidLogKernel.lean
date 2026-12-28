import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
/-! # Actual Upsilon logarithmic spectral kernel on the tuned curve
Use Chester–Green–Pufu–Wang–Wen arXiv:2008.02713 Eq.2.4,
B.6 as the physical regularized determinant input. With b=e^s,
Q/2=cosh s, take the actual four Upsilon integrands, including
their common subtraction and the hyper mass. Their exact
combined integrand can be simplified by complex hyperbolic
identities. Along m=i sinh s it is independent of s *pointwise*
at every positive spectral parameter. This is independent of
the finite-product corner proof; no interchange of unregulated
integrals is required.
-/
open Complex
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidLogKernel

def den(s w:ℝ):ℝ:=Real.sinh (w*Real.exp s)*Real.sinh (w*Real.exp (-s))
def block(s w:ℝ)(x:ℂ):ℂ:=
  ((Real.exp (-2*w):ℂ)*((Real.cosh s:ℂ)-x)^2-
    Complex.sinh ((w:ℂ)*((Real.cosh s:ℂ)-x))^2/(den s w:ℂ))/(w:ℂ)
def original(s w z:ℝ)(m:ℂ):ℂ:=
  block s w (Complex.I*(z:ℂ))+block s w (-Complex.I*(z:ℂ))-
    block s w ((Real.cosh s:ℂ)+Complex.I*m+Complex.I*(z:ℂ))-
    block s w ((Real.cosh s:ℂ)+Complex.I*m-Complex.I*(z:ℂ))

def kernel(s w z:ℝ)(m:ℂ):ℂ:=
  2*(Real.exp (-2*w):ℂ)*((Real.cosh s:ℂ)^2+m^2)/(w:ℂ)-
    ((Real.cosh (2*w*Real.cosh s):ℂ)-Complex.cos ((2*w:ℝ)*m))*
      (Real.cos (2*w*z):ℂ)/((w*den s w:ℝ):ℂ)

theorem den_pos {w:ℝ}(W:0<w)(s:ℝ):0<den s w:=by
  unfold den
  exact mul_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.sinh_pos_iff.mpr (by positivity))

theorem pair_sinh(A B:ℂ):
    Complex.sinh (A+B)^2+Complex.sinh (A-B)^2=
      Complex.cosh (2*A)*Complex.cosh (2*B)-1:=by
  have H(x:ℂ):Complex.cosh (2*x)=1+2*Complex.sinh x^2:=by
    rw [Complex.cosh_two_mul]
    linear_combination Complex.cosh_sq_sub_sinh_sq x
  have K:Complex.cosh (2*(A+B))+Complex.cosh (2*(A-B))=
      2*Complex.cosh (2*A)*Complex.cosh (2*B):=by
    rw [show 2*(A+B)=2*A+2*B by ring,show 2*(A-B)=2*A-2*B by ring,Complex.cosh_add,Complex.cosh_sub]
    ring
  rw [H (A+B),H (A-B)] at K
  linear_combination K/2

theorem vector_sinh(s w z:ℝ):
    Complex.sinh ((w:ℂ)*((Real.cosh s:ℂ)-Complex.I*(z:ℂ)))^2+
      Complex.sinh ((w:ℂ)*((Real.cosh s:ℂ)-(-Complex.I*(z:ℂ))))^2=
      (Real.cosh (2*w*Real.cosh s):ℂ)*(Real.cos (2*w*z):ℂ)-1:=by
  rw [show (w:ℂ)*((Real.cosh s:ℂ)-Complex.I*(z:ℂ))=(w:ℂ)*(Real.cosh s:ℂ)-(w:ℂ)*(z:ℂ)*Complex.I by ring,
    show (w:ℂ)*((Real.cosh s:ℂ)-(-Complex.I*(z:ℂ)))=(w:ℂ)*(Real.cosh s:ℂ)+(w:ℂ)*(z:ℂ)*Complex.I by ring,add_comm,
    pair_sinh,show 2*((w:ℂ)*(z:ℂ)*Complex.I)=(2*w*z:ℝ)*Complex.I by push_cast;ring,
    Complex.cosh_mul_I]
  rw [show 2*((w:ℂ)*(Real.cosh s:ℂ))=(2*w*Real.cosh s:ℝ) by push_cast;ring,←Complex.ofReal_cosh,←Complex.ofReal_cos]

theorem hyper_sinh(s w z:ℝ)(m:ℂ):
    Complex.sinh ((w:ℂ)*((Real.cosh s:ℂ)-((Real.cosh s:ℂ)+Complex.I*m+Complex.I*(z:ℂ))))^2+
      Complex.sinh ((w:ℂ)*((Real.cosh s:ℂ)-((Real.cosh s:ℂ)+Complex.I*m-Complex.I*(z:ℂ))))^2=
      Complex.cos ((2*w:ℝ)*m)*(Real.cos (2*w*z):ℂ)-1:=by
  rw [show (w:ℂ)*((Real.cosh s:ℂ)-((Real.cosh s:ℂ)+Complex.I*m+Complex.I*(z:ℂ)))=
       -(w:ℂ)*m*Complex.I-(w:ℂ)*(z:ℂ)*Complex.I by ring,
    show (w:ℂ)*((Real.cosh s:ℂ)-((Real.cosh s:ℂ)+Complex.I*m-Complex.I*(z:ℂ)))=
       -(w:ℂ)*m*Complex.I+(w:ℂ)*(z:ℂ)*Complex.I by ring,add_comm,pair_sinh,
    show 2*(-(w:ℂ)*m*Complex.I)=-((2*w:ℝ)*m*Complex.I) by push_cast;ring,
    Complex.cosh_neg,Complex.cosh_mul_I,
    show 2*((w:ℂ)*(z:ℂ)*Complex.I)=(2*w*z:ℝ)*Complex.I by push_cast;ring,
    Complex.cosh_mul_I]
  rw [←Complex.ofReal_cos (2*w*z)]

theorem quadratic_pair(s z:ℝ)(m:ℂ):
    ((Real.cosh s:ℂ)-Complex.I*(z:ℂ))^2+((Real.cosh s:ℂ)-(-Complex.I*(z:ℂ)))^2-
    ((Real.cosh s:ℂ)-((Real.cosh s:ℂ)+Complex.I*m+Complex.I*(z:ℂ)))^2-
    ((Real.cosh s:ℂ)-((Real.cosh s:ℂ)+Complex.I*m-Complex.I*(z:ℂ)))^2=
    2*((Real.cosh s:ℂ)^2+m^2):=by
  linear_combination -2*m^2*Complex.I_sq

theorem actual_kernel(s w z:ℝ)(m:ℂ):
    original s w z m=kernel s w z m:=by
  unfold original block kernel
  -- group the four original terms using ring arithmetic first
  calc
    _=(Real.exp (-2*w):ℂ)*
      (((Real.cosh s:ℂ)-Complex.I*(z:ℂ))^2+((Real.cosh s:ℂ)-(-Complex.I*(z:ℂ)))^2-
      ((Real.cosh s:ℂ)-((Real.cosh s:ℂ)+Complex.I*m+Complex.I*(z:ℂ)))^2-
      ((Real.cosh s:ℂ)-((Real.cosh s:ℂ)+Complex.I*m-Complex.I*(z:ℂ)))^2)/(w:ℂ)-
      ((Complex.sinh ((w:ℂ)*((Real.cosh s:ℂ)-Complex.I*(z:ℂ)))^2+
      Complex.sinh ((w:ℂ)*((Real.cosh s:ℂ)-(-Complex.I*(z:ℂ))))^2)-
      (Complex.sinh ((w:ℂ)*((Real.cosh s:ℂ)-((Real.cosh s:ℂ)+Complex.I*m+Complex.I*(z:ℂ))))^2+
      Complex.sinh ((w:ℂ)*((Real.cosh s:ℂ)-((Real.cosh s:ℂ)+Complex.I*m-Complex.I*(z:ℂ))))^2))/((w*den s w:ℝ):ℂ):=by
        push_cast
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
    _=_:=by rw [quadratic_pair,vector_sinh,hyper_sinh];ring

theorem den_identity(s w:ℝ):
    2*den s w=Real.cosh (2*w*Real.cosh s)-Real.cosh (2*w*Real.sinh s):=by
  unfold den
  rw [←Real.cosh_add_sinh,←Real.cosh_sub_sinh]
  have H(A B:ℝ):2*Real.sinh A*Real.sinh B=Real.cosh (A+B)-Real.cosh (A-B):=by rw [Real.cosh_add,Real.cosh_sub];ring
  rw [←mul_assoc,H]
  rw [show w*(Real.cosh s+Real.sinh s)+w*(Real.cosh s-Real.sinh s)=2*w*Real.cosh s by ring,
    show w*(Real.cosh s+Real.sinh s)-w*(Real.cosh s-Real.sinh s)=2*w*Real.sinh s by ring]

theorem tuned_kernel {w:ℝ}(W:0<w)(s z:ℝ):
    original s w z (Complex.I*(Real.sinh s:ℂ))=
      (2*((Real.exp (-2*w):ℂ)-(Real.cos (2*w*z):ℂ))/(w:ℂ)):=by
  rw [actual_kernel]
  unfold kernel
  have A:(Complex.I*(Real.sinh s:ℂ))^2= -((Real.sinh s:ℂ)^2):=by rw [mul_pow,Complex.I_sq];ring
  have H:((Real.cosh s:ℂ)^2-(Real.sinh s:ℂ)^2)=1:=by exact_mod_cast Real.cosh_sq_sub_sinh_sq s
  have E:Complex.cos ((2*w:ℝ)*(Complex.I*(Real.sinh s:ℂ)))=(Real.cosh (2*w*Real.sinh s):ℂ):=by
    rw [show (2*w:ℝ)*(Complex.I*(Real.sinh s:ℂ))=(2*w*Real.sinh s:ℝ)*Complex.I by push_cast;ring,
      Complex.cos_mul_I]
    rw [←Complex.ofReal_cosh]
  rw [A,←sub_eq_add_neg,H,E]
  have D:((Real.cosh (2*w*Real.cosh s):ℂ)-(Real.cosh (2*w*Real.sinh s):ℂ))=2*(den s w:ℂ):=by
    exact_mod_cast (den_identity s w).symm
  rw [D]
  push_cast
  field_simp [show (w:ℂ)≠0 by exact_mod_cast W.ne',show (den s w:ℂ)≠0 by exact_mod_cast (den_pos W s).ne'] <;>ring

#print axioms actual_kernel
#print axioms tuned_kernel
end AdS5CFT4.Localization.EllipsoidLogKernel
