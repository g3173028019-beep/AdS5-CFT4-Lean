import AdS5CFT4.SUSY.NSBoundaryReflection
import AdS5CFT4.Gauge.Variation
/-! Actual polynomial half-space reflection in the four physical
coordinates, x³→−x³. It is a ring endomorphism, with the true
coordinate derivative chain rule derived by polynomial induction.
Thus odd/even field boundary jets follow from genuinely reflected
polynomial extensions; no arbitrary derivative assumption. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.IIBSpin.NSBoundary
open Janus ClassicalSYM AdS5CFT4.Gauge
abbrev P4:=MvPolynomial Space ℂ
abbrev pc:Chart P4:=polynomialChart ℂ
def spaceSign(μ:Space):ℂ:=if μ=3 then -1 else 1
lemma space_sign_sq(μ:Space):spaceSign μ*spaceSign μ=1:=by unfold spaceSign;split_ifs <;>norm_num
def reflectPoly:P4→+*P4:=MvPolynomial.eval₂Hom C (fun μ=>C (spaceSign μ)*X μ)
lemma reflectC(c:ℂ):reflectPoly (C c)=C c:=by simp [reflectPoly]
lemma reflectX(μ:Space):reflectPoly (X μ)=C (spaceSign μ)*X μ:=by simp [reflectPoly]
theorem true_reflect_derivative(μ:Space)(f:P4):
 pderiv μ (reflectPoly f)=C (spaceSign μ)*reflectPoly (pderiv μ f):=by
 induction f using MvPolynomial.induction_on with
 | C a => simp [reflectC]
 | add f g hf hg =>
   simp only [map_add,hf,hg,mul_add]
 | mul_X f i hf =>
   simp only [map_mul,reflectX,pderiv_mul,hf,map_add,pderiv_C,zero_mul,zero_add,pderiv_X]
   by_cases H:μ=i
   · subst i
     simp [reflectC] <;>ring
   · have H':i≠μ:=Ne.symm H
     simp [H,H',reflectC] <;>ring
theorem true_fixed_evaluation(x:Space→ℂ)(hx:x 3=0)(f:P4):
 MvPolynomial.eval x (reflectPoly f)=MvPolynomial.eval x f:=by
 induction f using MvPolynomial.induction_on with
 | C a=>simp [reflectC]
 | add f g hf hg=>simp [hf,hg]
 | mul_X f i hf=>
   rw [map_mul,reflectX,map_mul,hf]
   simp only [map_mul,eval_C,eval_X]
   by_cases h:i=3
   · rw [h,hx];simp
   · simp [spaceSign,h]
theorem actual_odd_value(x:Space→ℂ)(hx:x 3=0)(f:P4)
 (h:reflectPoly f= -f):MvPolynomial.eval x f=0:=by
 have H:=true_fixed_evaluation x hx f
 rw [h,map_neg] at H
 linear_combination -H/2
theorem actual_parity_derivative(x:Space→ℂ)(hx:x 3=0)(μ:Space)(s:ℂ)(f:P4)
 (h:reflectPoly f=C s*f)(H:spaceSign μ*s= -1):
 MvPolynomial.eval x (pderiv μ f)=0:=by
 have D:=true_reflect_derivative μ f
 rw [h,pderiv_mul,pderiv_C,zero_mul,zero_add] at D
 have E:=congrArg (MvPolynomial.eval x) D
 rw [map_mul,map_mul,eval_C,eval_C,true_fixed_evaluation x hx] at E
 have F:=space_sign_sq μ
 have hs:s= -(spaceSign μ):=by
  calc
   s=(spaceSign μ*spaceSign μ)*s:=by rw [F,one_mul]
   _=spaceSign μ*(spaceSign μ*s):=by ring
   _=_:=by rw [H];ring
 have nz:spaceSign μ≠0:=by intro z;rw [z,zero_mul] at F;norm_num at F
 rw [hs] at E
 have T:(2*spaceSign μ)*MvPolynomial.eval x (pderiv μ f)=0:=by linear_combination -E
 exact (mul_eq_zero.mp T).resolve_left (mul_ne_zero (by norm_num) nz)
#print axioms true_reflect_derivative
#print axioms true_fixed_evaluation
#print axioms actual_odd_value
#print axioms actual_parity_derivative
end AdS5CFT4.SUSY.IIBSpin.NSBoundary
