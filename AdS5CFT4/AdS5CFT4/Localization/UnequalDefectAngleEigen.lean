import AdS5CFT4.Localization.UnequalDefectAngularOrthogonal
import AdS5CFT4.SUSY.RChannelRodrigues
/-! Reuse the previously verified mathematical shifted Legendre eigenvalue
equation in this genuinely different angular SO(3) channel. The normalized
polynomial from the measured projection is exactly the same Rodrigues
family, with x=(1+η)/2 (opposite η convention to the old R-channel). -/
noncomputable section
open Polynomial Real
namespace AdS5CFT4.Localization.UnequalDefect

open AdS5CFT4.SUSY.RChannel

theorem ang_from_rod(s:ℕ):angPoly s=C ((-1:ℝ)^s)*realLeg s:=by
  unfold angPoly
  have K:qPoly s=rod s:=rfl
  rw [K,rodrigues,←mul_assoc,←C_mul]
  congr 1
  field_simp [show (s.factorial:ℝ)≠0 by positivity]

def angGPoly(s:ℕ):ℝ[X]:=C ((4:ℝ)^s/((2*s).choose s:ℝ))*angPoly s
lemma angG_eval(s:ℕ)(x:ℝ):(angGPoly s).eval x=normalizedAngle s x:=by
  rw [angGPoly,eval_mul,eval_C,angPoly_eval,normalizedAngle]

lemma angG_degree(s:ℕ):(angGPoly s).natDegree≤s:=
  (natDegree_C_mul_le _ _).trans (ang_degree s)
lemma angG_top(s:ℕ):(angGPoly s).coeff s=(4:ℝ)^s:=by
  unfold angGPoly
  rw [coeff_C_mul,ang_top]
  have Z:((2*s).choose s:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (show s≤2*s by omega)).ne'
  field_simp [Z]

lemma real_leg_eigen(s:ℕ):
    derivative ((X-X^2)*derivative (realLeg s))=C (-(s:ℝ)*(s+1))*realLeg s:=by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  have C0:(C (-(s:ℝ)*(s+1)):ℝ[X]).map Complex.ofRealHom=
        C (-(s:ℂ)*(s+1)):=by
    rw [Polynomial.map_C]
    simp
  rw [←derivative_map,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_pow,
    Polynomial.map_X,←derivative_map,realLeg_map,Polynomial.map_mul,C0,realLeg_map]
  exact leg_eigen s

lemma leg_eigen_scaled (p:ℝ[X])(s:ℕ)(c:ℝ)
    (E:derivative ((X-X^2)*derivative p)=C (-(s:ℝ)*(s+1))*p):
    derivative ((X-X^2)*derivative (C c*p))=C (-(s:ℝ)*(s+1))*(C c*p):=by
  rw [derivative_C_mul,mul_left_comm,derivative_C_mul,E]
  ring

theorem actual_angle_eigen(s:ℕ)(x:ℝ):
    (x-x^2)*(derivative (derivative (angGPoly s))).eval x+
      (1-2*x)*(derivative (angGPoly s)).eval x+(s:ℝ)*(s+1)*(angGPoly s).eval x=0:=by
  have E:derivative ((X-X^2)*derivative (angGPoly s))=C (-(s:ℝ)*(s+1))*angGPoly s:=by
    rw [angGPoly,ang_from_rod]
    exact leg_eigen_scaled _ s _ (leg_eigen_scaled _ s _ (real_leg_eigen s))
  rw [derivative_mul,derivative_sub,derivative_X,derivative_X_pow] at E
  have H:=congrArg (fun p:ℝ[X]=>p.eval x) E
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one,eval_natCast,eval_C] at H
  change (1-(2:ℝ)*x^1)*(derivative (angGPoly s)).eval x+
      (x-x^2)*(derivative (derivative (angGPoly s))).eval x=
      (-(s:ℝ)*(s+1))*(angGPoly s).eval x at H
  linear_combination H

#print axioms ang_from_rod
#print axioms actual_angle_eigen
end AdS5CFT4.Localization.UnequalDefect
