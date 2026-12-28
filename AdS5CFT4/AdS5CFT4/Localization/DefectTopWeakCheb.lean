import AdS5CFT4.Localization.DefectTopWeakMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
/-! # Independent weak endpoint: true semicircle Chebyshev-II basis
The angular substitution of the actual semicircle measure converts
each norm into an ordinary sine-mode integral. No discrete orthogonal
polynomial measure is assumed in place of the localization density. -/
open Real Polynomial Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional

def weakPoly(n:ℕ):ℝ[X]:=Polynomial.Chebyshev.S ℝ (n:ℤ)
@[simp] theorem weakPoly_zero:weakPoly 0=1:=by simp [weakPoly]
@[simp] theorem weakPoly_one:weakPoly 1=X:=by simp [weakPoly]
theorem weakPoly_rec(n:ℕ):weakPoly (n+2)=X*weakPoly (n+1)-weakPoly n:=by
  simpa [weakPoly] using Polynomial.Chebyshev.S_add_two ℝ (n:ℤ)

theorem weakPoly_coeffs(n:ℕ):
    (weakPoly n).coeff n=1 ∧ ∀k:ℕ,n<k→(weakPoly n).coeff k=0:=by
  induction n using Nat.twoStepInduction with
  | zero =>
    constructor
    · simp
    · intro k K; simp [coeff_one,show k≠0 by omega]
  | one =>
    constructor
    · simp
    · intro k K; simpa only [weakPoly_one] using (coeff_X_of_ne_one (R:=ℝ) (n:=k) (by omega))
  | more n A B =>
    rw [weakPoly_rec]
    constructor
    · rw [coeff_sub,show n+2=n+1+1 by omega,coeff_X_mul,B.1,A.2 _ (by omega),sub_zero]
    · intro k K
      have E:k=k-1+1:=by omega
      rw [coeff_sub,E,coeff_X_mul,B.2 _ (by omega),A.2 _ (by omega),sub_zero]

theorem weakPoly_step(k:ℕ)(K:0<k):X*weakPoly k=weakPoly (k+1)+weakPoly (k-1):=by
  have E:=weakPoly_rec (k-1)
  rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at E
  rw [E];ring

theorem cos_integer_period(k:ℤ):(∫θ in (0:ℝ)..π,cos ((k:ℝ)*θ))=if k=0 then π else 0:=by
  by_cases K:k=0
  · subst k;simp
  · have H:(k:ℝ)≠0:=by exact_mod_cast K
    rw [intervalIntegral.integral_comp_mul_left _ H]
    simp [integral_cos,sin_int_mul_pi,K,smul_eq_mul]

theorem sine_orthogonal(p q:ℕ):(∫θ in (0:ℝ)..π,sin (((p:ℝ)+1)*θ)*sin (((q:ℝ)+1)*θ))=
    if p=q then π/2 else 0:=by
  have E(θ:ℝ):sin (((p:ℝ)+1)*θ)*sin (((q:ℝ)+1)*θ)=
    (cos ((((p:ℤ)-q:ℤ):ℝ)*θ)-cos ((((p:ℤ)+q+2:ℤ):ℝ)*θ))/2:=by
    push_cast
    rw [show ((p:ℝ)-q)*θ=((p:ℝ)+1)*θ-((q:ℝ)+1)*θ by ring,
      show ((p:ℝ)+q+2)*θ=((p:ℝ)+1)*θ+((q:ℝ)+1)*θ by ring,cos_add,cos_sub]
    ring
  simp_rw [E]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),cos_integer_period,cos_integer_period]
  by_cases H:p=q
  · subst q;simp [show (p:ℤ)+p+2≠0 by omega]
  · simp [H,show (p:ℤ)-q≠0 by omega,show (p:ℤ)+q+2≠0 by omega]

theorem weak_angular(n:ℕ)(θ:ℝ):
    (weakPoly n).eval (-2*cos θ)*sin θ=sin (((n:ℝ)+1)*(π-θ)):=by
  have H:=Polynomial.Chebyshev.S_two_mul_real_cos (n:=(n:ℤ)) (θ:=π-θ)
  simp only [cos_pi_sub,sin_pi_sub,Int.cast_natCast,Int.cast_add,Int.cast_one] at H
  simpa [weakPoly,mul_neg] using H

theorem weak_orthogonal(p q:ℕ):semicircleE (weakPoly p*weakPoly q)=if p=q then 1 else 0:=by
  change semicircle (fun x↦(weakPoly p*weakPoly q).eval x)=_
  rw [semicircle_angular _ (by fun_prop)]
  have E(θ:ℝ):sin θ^2*(weakPoly p*weakPoly q).eval (-2*cos θ)=
      sin (((p:ℝ)+1)*(π-θ))*sin (((q:ℝ)+1)*(π-θ)):=by
    rw [eval_mul,show sin θ^2*((weakPoly p).eval (-2*cos θ)*(weakPoly q).eval (-2*cos θ))=
      ((weakPoly p).eval (-2*cos θ)*sin θ)*((weakPoly q).eval (-2*cos θ)*sin θ) by ring,
      weak_angular,weak_angular]
  have D:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π)
    (fun θ:ℝ↦sin (((p:ℝ)+1)*θ)*sin (((q:ℝ)+1)*θ)) π
  simp only [sub_self,sub_zero] at D
  simp_rw [E]
  rw [D,sine_orthogonal]
  by_cases H:p=q
  · rw [if_pos H,if_pos H]
    field_simp [Real.pi_ne_zero]
  · simp [H]
#print axioms weak_orthogonal
#print axioms weakPoly_coeffs
end AdS5CFT4.Localization.DefectTopFunctional
