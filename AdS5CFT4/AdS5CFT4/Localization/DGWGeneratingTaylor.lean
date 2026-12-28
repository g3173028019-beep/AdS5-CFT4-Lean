import Mathlib
/-! # Literal normalized Taylor coefficients and monomial shifts
The finite Leibniz sum at the actual origin collapses exactly to
one term; no formal coefficient matching without derivatives.
Only smoothness at zero is required, not any claim of global convergence.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWGeneratingTaylor
def coeff(n:ℕ)(f:ℝ→ℝ):ℝ:=iteratedDeriv n f 0/n.factorial
def shifted(k:ℕ)(f:ℝ→ℝ)(z:ℝ):ℝ:=z^k*f z
theorem coeff_add(n:ℕ){f g:ℝ→ℝ}(F:ContDiffAt ℝ n f 0)(G:ContDiffAt ℝ n g 0):
  coeff n (fun z↦f z+g z)=coeff n f+coeff n g:=by
  unfold coeff;rw [iteratedDeriv_fun_add F G];ring
theorem coeff_scale(n:ℕ)(c:ℝ)(f:ℝ→ℝ):
  coeff n (fun z↦c*f z)=c*coeff n f:=by
  unfold coeff;rw [iteratedDeriv_const_mul_field];ring
theorem coeff_shift{n:ℕ}(k:ℕ){f:ℝ→ℝ}(F:ContDiffAt ℝ n f 0):
    coeff n (shifted k f)=if k≤n then coeff (n-k) f else 0:=by
  unfold coeff shifted
  rw [iteratedDeriv_fun_mul (by fun_prop) F]
  simp_rw [iteratedDeriv_fun_pow_zero]
  by_cases H:k≤n
  · simp only [if_pos H]
    rw [sum_eq_single k]
    · have E:((n.choose k:ℕ):ℝ)*k.factorial*(n-k).factorial=n.factorial:=by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial H
      rw [if_pos rfl]
      have Z:(n.factorial:ℝ)≠0:=by positivity
      have Y:((n-k).factorial:ℝ)≠0:=by positivity
      field_simp [Y,Z]
      linear_combination iteratedDeriv (n-k) f 0*E
    · intro j _ K
      rw [if_neg K]
      ring
    · intro J
      exact (J (mem_range.mpr (by omega))).elim
  · simp only [if_neg H]
    rw [sum_eq_zero]
    · simp
    · intro j J
      rw [if_neg (by intro E;subst j;exact H (Nat.lt_succ_iff.mp (mem_range.mp J)))]
      ring
theorem coeff_deriv(n:ℕ)(f:ℝ→ℝ):
    coeff n (deriv f)=(n+1:ℕ)*coeff (n+1) f:=by
  unfold coeff
  rw [←iteratedDeriv_succ',Nat.factorial_succ]
  push_cast
  field_simp
  <;>ring
theorem coeff_second(n:ℕ)(f:ℝ→ℝ):
    coeff n (deriv (deriv f))=(n+1:ℕ)*(n+2:ℕ)*coeff (n+2) f:=by
  rw [coeff_deriv,coeff_deriv]
  push_cast;ring
theorem coeff_eventual(n:ℕ){f g:ℝ→ℝ}(E:f=ᶠ[𝓝 (0:ℝ)]g):coeff n f=coeff n g:=by
  unfold coeff;rw [E.iteratedDeriv_eq n]
#print axioms coeff_shift
#print axioms coeff_deriv
#print axioms coeff_second
end AdS5CFT4.Localization.DGWGeneratingTaylor
