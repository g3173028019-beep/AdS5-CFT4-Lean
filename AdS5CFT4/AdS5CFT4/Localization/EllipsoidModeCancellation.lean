import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! # Actual finite rectangular Upsilon mode cancellation at tuned mass
At b>0, shifted mass im=(b−b⁻¹)/2 makes the adjoint hypermultiplet
argument b±iz. The pair of vector roots ±iz and their hyper
partners have literal lattice product factors x_{mn}²+z²,
where x_{mn}=mb+n/b. The four neighboring factors telescope
to the four corners of any rectangular mode cutoff. No individual
divergent double product is treated as convergent; the residual
edge counterterm is independent of z. This is the real positive
one-loop pair at the specified imaginary-mass branch.
-/
open Finset Real
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidModeCancellation

theorem telescoping (f:ℕ→ℝ)(F:∀n,f n≠0)(M:ℕ):
    (∏n∈range M,f n/f (n+1))=f 0/f M:=by
  induction M with
  | zero => simp [F]
  | succ M IH =>
    rw [prod_range_succ,IH]
    field_simp [F] <;>ring

theorem rectangle(f:ℕ→ℕ→ℝ)(F:∀m n,f m n≠0)(M K:ℕ):
    (∏m∈range M,∏n∈range K,(f m n*f (m+1) (n+1))/(f (m+1) n*f m (n+1)))=
      f 0 0*f M K/(f M 0*f 0 K):=by
  have H(m:ℕ):
      (∏n∈range K,(f m n*f (m+1) (n+1))/(f (m+1) n*f m (n+1)))=
      (f m 0/f m K)/(f (m+1) 0/f (m+1) K):=by
    have E(n:ℕ):(f m n*f (m+1) (n+1))/(f (m+1) n*f m (n+1))=
        (f m n/f (m+1) n)/(f m (n+1)/f (m+1) (n+1)):=by field_simp [F] <;>ring
    simp_rw [E]
    rw [telescoping _ (fun n ↦div_ne_zero (F _ _) (F _ _))]
    field_simp [F] <;>ring
  simp_rw [H]
  rw [telescoping _ (fun n ↦div_ne_zero (F _ _) (F _ _))]
  field_simp [F] <;>ring

def level(b:ℝ)(m n:ℕ):ℝ:=(m:ℝ)*b+n/b
def mode(b z:ℝ)(m n:ℕ):ℝ:=(level b m n)^2+z^2
def detPair(b z:ℝ)(M K:ℕ):ℝ:=
  ∏m∈range M,∏n∈range K,
    mode b z m n*mode b z (m+1) (n+1)/(mode b z (m+1) n*mode b z m (n+1))

theorem mode_pos {z:ℝ}(Z:z≠0)(b:ℝ)(m n:ℕ):0<mode b z m n:=by unfold mode;nlinarith [sq_pos_of_ne_zero Z]

theorem mode_shifts(b:ℝ)(m n:ℕ):
    level b (m+1) n=level b m n+b ∧
    level b m (n+1)=level b m n+1/b ∧
    level b (m+1) (n+1)=level b m n+(b+1/b):=by
  unfold level
  push_cast
  constructor
  · ring
  · constructor <;>ring

theorem exact_pair {z:ℝ}(Z:z≠0)(b:ℝ)(M K:ℕ):
    detPair b z M K=z^2*((M*b+K/b)^2+z^2)/(((M:ℝ)*b)^2+z^2)/((K/b)^2+z^2):=by
  unfold detPair
  rw [rectangle _ (fun m n ↦(mode_pos Z b m n).ne')]
  unfold mode level
  simp only [Nat.cast_zero,zero_mul,zero_div,zero_add,add_zero,zero_pow (by decide : 2≠0)]
  rw [div_div]

#print axioms rectangle
#print axioms exact_pair
end AdS5CFT4.Localization.EllipsoidModeCancellation
