import AdS5CFT4.Perturbative.QSCHahnMomentNewton

/-! Actual high-spin reciprocal polynomial of the
physical twist-two leading QSC roots. Its recurrence
is derived from the measured continuous-Hahn polynomial
and the finite nonzero normalization, then identified
as the *literal* product over all n distinct real roots.
This is the exact finite-spin object used to extract
moments, not a limiting root-density hypothesis. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial Finset
open scoped BigOperators

def flipHahn:ℕ→Polynomial ℂ
  | 0 => 1
  | 1 => 1
  | n+2 => flipHahn (n+1)-C (jacBeta n:ℂ)*X^2*flipHahn n

theorem flip_eval_pair(n:ℕ)(z:ℂ)(Z:z≠0):
    (flipHahn n).eval z=z^n*jacValue n z⁻¹ ∧
    (flipHahn (n+1)).eval z=z^(n+1)*jacValue (n+1) z⁻¹:=by
  induction n with
  | zero=>simp [flipHahn,jacValue_zero,jacValue_one,Z]
  | succ n ih=>
    refine ⟨ih.2,?_⟩
    rw [show flipHahn (n+2)=flipHahn (n+1)-C (jacBeta n:ℂ)*X^2*flipHahn n by rfl]
    simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    rw [ih.1,ih.2,jacValue_rec]
    simp only [pow_succ]
    field_simp [Z]
    <;>ring

theorem flip_eval(n:ℕ)(z:ℂ)(Z:z≠0):
    (flipHahn n).eval z=z^n*jacValue n z⁻¹:=(flip_eval_pair n z Z).1

def actualRoot(n:ℕ)(i:Fin n):ℂ:=(rootOrder n i:ℝ)
theorem jac_ordered(n:ℕ)(z:ℂ):jacValue n z=∏i:Fin n,(z-actualRoot n i):=by
  have H:=q_ordered_product n z
  rw [q_jacobi] at H
  exact mul_left_cancel₀ (jacScale_ne n) H

theorem flip_actual_product(n:ℕ):
    flipHahn n=recipProduct (univ:Finset (Fin n)) (actualRoot n):=by
  apply Polynomial.eq_of_infinite_eval_eq
  have I:Function.Injective (fun k:ℕ=>(k:ℂ)+1):=by
    intro k l H
    exact_mod_cast add_right_cancel H
  apply (Set.infinite_range_of_injective I).mono
  rintro z ⟨k,rfl⟩
  have Z:((k:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero k
  change (flipHahn n).eval ((k:ℂ)+1)=(recipProduct _ _).eval ((k:ℂ)+1)
  rw [flip_eval n _ Z,jac_ordered,recipProduct,eval_prod]
  let z:ℂ:=(k:ℂ)+1
  change z^n*(∏ i : Fin n, (z⁻¹-actualRoot n i))=
    ∏i:Fin n,(1-C (actualRoot n i)*X:Polynomial ℂ).eval z
  have A:z^n=∏i:Fin n,z:=by simp
  rw [A,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp
  field_simp [show z≠0 from Z]
  <;>ring

#print axioms flip_eval
#print axioms flip_actual_product
end AdS5CFT4.Perturbative.QSC.Hahn
