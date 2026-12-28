import AdS5CFT4.Localization.GapGramDerivatives
/-! # True Gaussian bilateral Laplace transform, including polynomial injectivity
The variance-two measure is the literal pushforward of the standard Gaussian.
Derivatives act by x multiplication, Stein converts source multiplication
back to polynomial operations, and injectivity follows by descending the
polynomial degree (never by fitting a finite collection of sources).
-/
noncomputable section
open Real ProbabilityTheory MeasureTheory Polynomial
namespace AdS5CFT4.Localization.GapRank

def G2(p:ℝ[X])(t:ℝ):ℝ:=∫z:ℝ,p.eval z*exp (t*z) ∂gaussianReal 0 2
def stretch(p:ℝ[X]):ℝ[X]:=p.comp (C (sqrt 2)*X)

theorem variance2_map:stdGaussian.map (fun x:ℝ↦sqrt 2*x)=gaussianReal 0 2:=by
  rw [gaussianReal_map_const_mul]
  simp only [mul_zero,mul_one]
  congr 1
  apply NNReal.eq
  exact sq_sqrt (by norm_num)

theorem G2_scaled(p:ℝ[X])(t:ℝ):G2 p t=gaussianPoly (stretch p) (sqrt 2*t):=by
  rw [G2,←variance2_map,integral_map (by fun_prop) (by fun_prop)]
  unfold gaussianPoly stretch
  simp only [eval_comp,eval_mul,eval_C,eval_X]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x↦by dsimp only [];rw [show t*(sqrt 2*x)=sqrt 2*t*x by ring])

theorem stretch_X(p:ℝ[X]):stretch (X*p)=C (sqrt 2)*(X*stretch p):=by
  unfold stretch
  rw [mul_comp,X_comp]
  ring

theorem G2_deriv(p:ℝ[X])(t:ℝ):HasDerivAt (G2 p) (G2 (X*p) t) t:=by
  rw [show G2 p=(fun t↦gaussianPoly (stretch p) (sqrt 2*t)) from funext (G2_scaled p)]
  have H:HasDerivAt (fun t:ℝ↦sqrt 2*t) (sqrt 2) t:=by simpa using (hasDerivAt_id' t).const_mul (sqrt 2)
  have A:HasDerivAt (fun t:ℝ↦gaussianPoly (stretch p) (sqrt 2*t))
      (gaussianPoly (X*stretch p) (sqrt 2*t)*sqrt 2) t:=(gp_deriv (stretch p) (sqrt 2*t)).comp t H
  apply A.congr_deriv
  rw [G2_scaled,stretch_X,gaussianPoly_C_mul,mul_comm]

theorem G2_add(p q:ℝ[X])(t:ℝ):G2 (p+q) t=G2 p t+G2 q t:=by
  simp only [G2_scaled,stretch,add_comp,gaussianPoly_add]
theorem G2_sub(p q:ℝ[X])(t:ℝ):G2 (p-q) t=G2 p t-G2 q t:=by
  simp only [G2_scaled,stretch,sub_comp,gaussianPoly_sub]
theorem G2_C_mul(c:ℝ)(p:ℝ[X])(t:ℝ):G2 (C c*p) t=c*G2 p t:=by
  simp only [G2_scaled,stretch,mul_comp,C_comp,gaussianPoly_C_mul]

theorem stretch_deriv(p:ℝ[X]):(stretch p).derivative=C (sqrt 2)*stretch p.derivative:=by
  unfold stretch
  rw [derivative_comp,derivative_mul,derivative_C,zero_mul,zero_add,derivative_X,mul_one]

def shift(p:ℝ[X]):ℝ[X]:=C (1/2:ℝ)*(X*p)-p.derivative

theorem shift_transform(p:ℝ[X])(t:ℝ):G2 (shift p) t=t*G2 p t:=by
  have h:sqrt (2:ℝ)^2=2:=sq_sqrt (by norm_num)
  have A:=gaussianPoly_stein (stretch p) (sqrt 2*t)
  rw [stretch_deriv,gaussianPoly_C_mul] at A
  rw [shift,G2_sub,G2_C_mul,G2_scaled (X*p),stretch_X,gaussianPoly_C_mul,G2_scaled p.derivative,G2_scaled p]
  linear_combination (norm:=ring_nf) (sqrt 2/2)*A+
    (t*gaussianPoly (stretch p) (sqrt 2*t)/2+gaussianPoly (stretch p.derivative) (sqrt 2*t)/2)*h

theorem unit_injective(p:ℝ[X])(H:∀t,gaussianPoly p t=0):p=0:=by
  by_cases P:p.derivative=0
  · have E:=eq_C_of_derivative_eq_zero P
    have A:=H 0
    rw [E] at A
    simp [gaussianPoly] at A
    rw [E,A,C_0]
  · have D:∀t,gaussianPoly p.derivative t=0:=by
      intro t
      have E:gaussianPoly p=(fun _↦(0:ℝ)):=funext H
      have F:=gp_deriv p t
      rw [E] at F
      have A:=F.unique (hasDerivAt_const t (0:ℝ))
      rw [gaussianPoly_stein,H,mul_zero,zero_add] at A
      exact A
    exact False.elim (P (unit_injective p.derivative D))
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt (derivative_ne_zero.mp P)

theorem G2_injective(p:ℝ[X])(H:∀t,G2 p t=0):p=0:=by
  have S:sqrt (2:ℝ)≠0:=by positivity
  have U:stretch p=0:=unit_injective (stretch p) (fun t↦by
    have E:=H (t/sqrt 2)
    rw [G2_scaled,show sqrt (2:ℝ)*(t/sqrt 2)=t by field_simp] at E
    exact E)
  ext k
  have E:=congrArg (fun p:ℝ[X]↦p.coeff k) U
  simp only [stretch,comp_C_mul_X_coeff,coeff_zero] at E
  simpa using (mul_eq_zero.mp E).resolve_right (pow_ne_zero k S)

#print axioms G2_deriv
#print axioms shift_transform
#print axioms G2_injective
end AdS5CFT4.Localization.GapRank
