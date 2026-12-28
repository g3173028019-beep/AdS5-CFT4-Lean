import AdS5CFT4.Perturbative.TwistThreeWilsonCoefficients
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Monic

/-! # Actual spin degree and regular shifted Bethe root equations.
The terminated polynomial has precisely physical degree 2M. Its roots
cannot differ by i (the genuine Baxter equation would create infinitely
many distinct roots); hence the shifted root equations are regular. This
does not assert real/simple roots or Bethe completeness. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistThreeWilson
open Complex Finset Polynomial
set_option linter.unusedSimpArgs false

theorem basis_shape (n:ℕ) : (basisPoly n).Monic ∧ (basisPoly n).natDegree=2*n := by
  induction n with
  | zero=>simp [basisPoly]
  | succ n ih =>
      have H : (X^2+C (((n:ℂ)+1/2)^2) : Polynomial ℂ).Monic :=
        monic_X_pow_add_C _ (by decide)
      rw [basisPoly]
      exact ⟨ih.1.mul H,by rw [ih.1.natDegree_mul H,ih.2,natDegree_X_pow_add_C];omega⟩

theorem topCoeff_ne_zero (M:ℕ) : coefficient M M≠0 := by
  intro E
  have H:=weighted_coefficient M M le_rfl
  rw [E,zero_mul,signedBin,Nat.choose_self,Nat.cast_one,mul_one] at H
  have a : ((M+M).choose M:ℂ)≠0:=by exact_mod_cast Nat.choose_ne_zero (show M≤M+M by omega)
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℂ)≠0)) a) H.symm

theorem true_degree (M:ℕ) : (Qpoly M).natDegree=2*M := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold Qpoly
    apply natDegree_sum_le_of_forall_le
    intro k hk
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [(basis_shape k).2]
    have :k≤M:=by simpa using mem_range.mp hk
    omega
  · rw [Qpoly,Polynomial.finsetSum_coeff,Finset.sum_eq_single M]
    · rw [coeff_C_mul,←(basis_shape M).2,(basis_shape M).1.coeff_natDegree,mul_one]
      exact topCoeff_ne_zero M
    · intro k hk ne
      have h:k<M:=by have:=mem_range.mp hk;omega
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [(basis_shape k).2];omega),mul_zero]
    · intro h;exact False.elim (h (mem_range.mpr (by omega)))

theorem minus_ne (M:ℕ) {u:ℂ} (h:Q M u=0) : u-I/2≠0 := by
  intro E
  have E':u=I/2:=sub_eq_zero.mp E
  rw [E',Q_half] at h;norm_num at h

theorem plus_ne (M:ℕ) {u:ℂ} (h:Q M u=0) : u+I/2≠0 := by
  intro E
  have E':u= -(I/2):=by linear_combination E
  rw [E',Q_even,Q_half] at h;norm_num at h

theorem shift_step (M:ℕ) {u:ℂ} (h:Q M u=0) (hplus:Q M (u+I)=0) : Q M (u-I)=0 := by
  have B:=baxter M u
  simp only [h,hplus,mul_zero,zero_add] at B
  exact (mul_eq_zero.mp B).resolve_left (pow_ne_zero _ (minus_ne M h))

theorem no_plus_root (M:ℕ) {u:ℂ} (h:Q M u=0) : Q M (u+I)≠0 := by
  intro hz
  have roots (n:ℕ) : Q M (u-(n:ℂ)*I)=0 ∧ Q M (u-(n:ℂ)*I+I)=0 := by
    induction n with
    | zero=>simpa using And.intro h hz
    | succ n ih=>
        have J:=shift_step M ih.1 ih.2
        push_cast
        rw [show u-((n:ℂ)+1)*I=u-(n:ℂ)*I-I by ring,
          show u-(n:ℂ)*I-I+I=u-(n:ℂ)*I by ring]
        exact ⟨J,ih.1⟩
  have inj:Function.Injective (fun n:ℕ=>u-(n:ℂ)*I) := by
    intro j k eq
    have E:((j:ℂ)-k)*I=0:=by linear_combination -eq
    have E':(j:ℂ)=k:=sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right Complex.I_ne_zero)
    exact_mod_cast E'
  apply nonzero M
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective inj).mono
  rintro x ⟨n,rfl⟩
  change (Qpoly M).eval (u-(n:ℂ)*I)=0
  rw [Q_eval]
  exact (roots n).1

theorem no_minus_root (M:ℕ) {u:ℂ} (h:Q M u=0) : Q M (u-I)≠0 := by
  intro H
  have E:=no_plus_root M H
  rw [show u-I+I=u by ring,h] at E
  exact E rfl

theorem regular_Bethe (M:ℕ) {u:ℂ} (h:Q M u=0) :
    ((u+I/2)/(u-I/2))^3= -Q M (u-I)/Q M (u+I) := by
  have B:=baxter M u
  simp only [h,mul_zero] at B
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 3 (minus_ne M h))).mpr
  apply (mul_right_cancel₀ (no_plus_root M h))
  calc
    _= -(u-I/2)^3*Q M (u-I) := by linear_combination B
    _=_ := by field_simp [no_plus_root M h] <;> ring

end AdS5CFT4.Perturbative.TwistThreeWilson
#print axioms AdS5CFT4.Perturbative.TwistThreeWilson.true_degree
#print axioms AdS5CFT4.Perturbative.TwistThreeWilson.regular_Bethe
