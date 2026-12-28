import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Exact third jet of a quadratic polynomial times a Gaussian with
a linear source. This computes the *derivative*, not just a guessed
coefficient of a formal expansion. -/
noncomputable section
open Complex
namespace AdS5CFT4.Localization.WallAngular

def p0(A B C:ℂ)(t:ℝ):ℂ:=A+B*t+C*(t:ℂ)^2
def p1(B C:ℂ)(t:ℝ):ℂ:=B+2*C*t
def p2(C:ℂ):ℂ:=2*C
def E(d e:ℂ)(t:ℝ):ℂ:=exp (d*t+e*(t:ℂ)^2)
def L(d e:ℂ)(t:ℝ):ℂ:=d+2*e*t
def g0(A B C d e:ℂ)(t:ℝ):ℂ:=p0 A B C t*E d e t
def g1(A B C d e:ℂ)(t:ℝ):ℂ:=(p1 B C t+L d e t*p0 A B C t)*E d e t
def g2(A B C d e:ℂ)(t:ℝ):ℂ:=
  (p2 C+2*L d e t*p1 B C t+((L d e t)^2+2*e)*p0 A B C t)*E d e t
def g3(A B C d e:ℂ)(t:ℝ):ℂ:=
  (3*L d e t*p2 C+3*((L d e t)^2+2*e)*p1 B C t+((L d e t)^3+6*e*L d e t)*p0 A B C t)*E d e t

theorem p0_D(A B C:ℂ)(t:ℝ):HasDerivAt (p0 A B C) (p1 B C t) t:=by
  have H:HasDerivAt (fun u:ℝ↦(u:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
  have J:HasDerivAt (fun u:ℝ↦(u:ℂ)^2) (2*(t:ℂ)) t:=by
    have K:HasDerivAt (fun z:ℂ↦z^2) (2*(t:ℂ)) (t:ℂ):=by simpa using hasDerivAt_pow 2 (t:ℂ)
    exact K.comp_ofReal
  convert ((H.const_mul B).const_add A).add (J.const_mul C) using 1
  · rfl
  · unfold p1;ring
theorem p1_D(B C:ℂ)(t:ℝ):HasDerivAt (p1 B C) (p2 C) t:=by
  convert (((hasDerivAt_id' t).ofReal_comp.const_mul (2*C)).const_add B) using 1
  · rfl
  · unfold p2;simp
theorem L_D(d e:ℂ)(t:ℝ):HasDerivAt (L d e) (2*e) t:=p1_D d e t
theorem E_D(d e:ℂ)(t:ℝ):HasDerivAt (E d e) (L d e t*E d e t) t:=by
  have H:HasDerivAt (fun u:ℝ↦(u:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
  have J:HasDerivAt (fun u:ℝ↦(u:ℂ)^2) (2*(t:ℂ)) t:=by
    have K:HasDerivAt (fun z:ℂ↦z^2) (2*(t:ℂ)) (t:ℂ):=by simpa using hasDerivAt_pow 2 (t:ℂ)
    exact K.comp_ofReal
  convert ((H.const_mul d).add (J.const_mul e)).cexp using 1
  · rfl
  · unfold L E;simp only [Pi.add_apply,Pi.mul_apply];ring
theorem g0_D(A B C d e:ℂ)(t:ℝ):HasDerivAt (g0 A B C d e) (g1 A B C d e t) t:=by
  convert (p0_D A B C t).mul (E_D d e t) using 1
  · rfl
  · unfold g1;ring
theorem g1_D(A B C d e:ℂ)(t:ℝ):HasDerivAt (g1 A B C d e) (g2 A B C d e t) t:=by
  convert ((p1_D B C t).add ((L_D d e t).mul (p0_D A B C t))).mul (E_D d e t) using 1
  · rfl
  · unfold g2;simp only [Pi.add_apply,Pi.mul_apply];ring
theorem g2_D(A B C d e:ℂ)(t:ℝ):HasDerivAt (g2 A B C d e) (g3 A B C d e t) t:=by
  have J:=((L_D d e t).pow 2).add_const (2*e)
  have H:=(((L_D d e t).const_mul 2).mul (p1_D B C t)).const_add (p2 C)
  convert (H.add (J.mul (p0_D A B C t))).mul (E_D d e t) using 1
  · rfl
  · unfold g3;simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply];ring
theorem g3_zero(A B C d e:ℂ):g3 A B C d e 0=A*(d^3+6*e*d)+3*B*(d^2+2*e)+6*C*d:=by
  simp [g3,p0,p1,p2,E,L];ring
#print axioms g2_D
#print axioms g3_zero
end AdS5CFT4.Localization.WallAngular
