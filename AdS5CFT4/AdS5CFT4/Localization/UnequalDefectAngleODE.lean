import AdS5CFT4.Localization.UnequalDefectAnglePullJet
import Mathlib.Algebra.Polynomial.Roots
/-! The actual angular chart of (5.8) transforms the measured
Legendre eigen-equation into a terminating hypergeometric equation
for T_s(w)=w^s G_s. Both sides have finite polynomial degree. -/
noncomputable section
open Polynomial Set Real
namespace AdS5CFT4.Localization.UnequalDefect

def pullOp (s:ℕ)(p:ℝ[X]):ℝ[X]:=
    X*derivative (derivative p)-X^3*derivative (derivative p)+
    C (-2*(s:ℝ))*derivative p+C (2*(s:ℝ)-2)*(X^2*derivative p)+C (2*(s:ℝ))*(X*p)

theorem pull_ode_point (s:ℕ){w:ℝ}(W:w≠0):
    (pullOp s (pull s)).eval w=0:=by
  have E:=actual_angle_eigen s (xOf w)
  change (xOf w-xOf w^2)*g2 s w+(1-2*xOf w)*g1 s w+(s:ℝ)*(s+1)*g0 s w=0 at E
  unfold pullOp
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  rw [pull_first s W,pull_second s W,pull_eval s W]
  change w*pulledSecond s w-w^3*pulledSecond s w+
    (-2*(s:ℝ))*pulledFirst s w+(2*(s:ℝ)-2)*(w^2*pulledFirst s w)+2*(s:ℝ)*(w*(w^s*g0 s w))=0
  have A:w*pulledSecond s w-w^3*pulledSecond s w+
    (-2*(s:ℝ))*pulledFirst s w+(2*(s:ℝ)-2)*(w^2*pulledFirst s w)+2*(s:ℝ)*(w*(w^s*g0 s w))=
      w^s*((w^2-1)/w)*((xOf w-xOf w^2)*g2 s w+(1-2*xOf w)*g1 s w+(s:ℝ)*(s+1)*g0 s w):=by
    unfold pulledFirst pulledSecond xOf xp xpp
    field_simp [W]
    ring
  rw [A,E,mul_zero]

theorem actual_pull_ode (s:ℕ):pullOp s (pull s)=0:=by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℝ)).mono
  intro w W
  change (pullOp s (pull s)).eval w=(0:ℝ[X]).eval w
  rw [pull_ode_point s (ne_of_gt W),eval_zero]

lemma pull_op_zero_coeff (s:ℕ)(p:ℝ[X]):
    (pullOp s p).coeff 0= -2*(s:ℝ)*p.coeff 1 :=by
  unfold pullOp
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul_zero,coeff_derivative,
    Nat.zero_add,Nat.cast_one,mul_one,coeff_X_pow_mul']
  norm_num

lemma pull_op_coeff (s k:ℕ)(p:ℝ[X]):
    (pullOp s p).coeff (k+1)=
      ((k:ℝ)+2)*((k:ℝ)+1-2*s)*p.coeff (k+2)+
        ((k:ℝ)+1)*(2*s-(k:ℝ))*p.coeff k :=by
  unfold pullOp
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative]
  rcases k with _|_ | k
  · rw [coeff_X_pow_mul',coeff_X_pow_mul']
    norm_num [coeff_derivative]
    ring
  · rw [coeff_X_pow_mul',coeff_X_pow_mul']
    norm_num [coeff_derivative]
    ring
  · rw [coeff_X_pow_mul,coeff_X_pow_mul]
    simp only [coeff_derivative,show ∀k:ℕ,k+1+1+1-3=k by omega,
      show ∀k:ℕ,k+1+1+1-2=k+1 by omega]
    push_cast
    ring

theorem angular_rec_head(s:ℕ):(-2*(s:ℝ))*(pull s).coeff 1=0:=by
  have H:=congrArg (fun p:ℝ[X]=>p.coeff 0) (actual_pull_ode s)
  rwa [pull_op_zero_coeff,coeff_zero] at H

theorem angular_rec(s k:ℕ):
    ((k:ℝ)+2)*((k:ℝ)+1-2*s)*(pull s).coeff (k+2)+
      ((k:ℝ)+1)*(2*s-(k:ℝ))*(pull s).coeff k=0:=by
  have H:=congrArg (fun p:ℝ[X]=>p.coeff (k+1)) (actual_pull_ode s)
  rwa [pull_op_coeff,coeff_zero] at H

#print axioms actual_pull_ode
#print axioms angular_rec
end AdS5CFT4.Localization.UnequalDefect
