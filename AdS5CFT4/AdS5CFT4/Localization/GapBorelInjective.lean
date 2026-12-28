import AdS5CFT4.Localization.GapBorelRationalNumerator
/-! # The finite Gaussian-moment Borel map is genuinely injective
Clear only the known common radial denominator. At t=−1 each
basis numerator has a strictly nonzero highest-pole coefficient,
as follows by induction directly from the rational recurrence.
Thus arbitrary finite Borel equality forces coefficient equality;
no interpolation from selected numerical ranks is involved.
-/
noncomputable section
open Real Polynomial Finset Set
namespace AdS5CFT4.Localization.GapBorel

def dnum(h:ℕ):ℝ[X]:=X*num h 1 3-X^2*num h 2 3

theorem num_neg_pos(h n m:ℕ):0 < (num h n m).eval (-1):=by
  induction h generalizing n m with
  | zero=>simp [num]
  | succ h ih=>
    rw [num]
    simp only [eval_sub,eval_mul,eval_add,eval_C,eval_X,eval_one,neg_add_cancel, mul_zero,
      zero_mul, mul_neg_one, neg_mul, one_mul, zero_sub, neg_neg]
    exact mul_pos (by positivity) (ih (n+1) (m+1))

theorem dnum_neg_ne(h:ℕ):(dnum h).eval (-1)≠0:=by
  unfold dnum
  simp only [eval_sub,eval_mul,eval_pow,eval_X,neg_one_mul,neg_sq,one_pow,one_mul]
  have A:=num_neg_pos h 1 3
  have B:=num_neg_pos h 2 3
  linarith

def polyBasis(a:ℕ→ℝ)(k:ℕ):ℝ[X]:=
    ∑h∈range (k+1),C (a h)*dnum h*(X+1)^(k-h)

theorem polyBasis_zero(a:ℕ→ℝ):polyBasis a 0=C (a 0)*dnum 0:=by simp [polyBasis]

theorem polyBasis_succ(a:ℕ→ℝ)(k:ℕ):
    polyBasis a (k+1)=(X+1)*polyBasis a k+C (a (k+1))*dnum (k+1):=by
  unfold polyBasis
  rw [sum_range_succ,Nat.sub_self,pow_zero,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro h H
  have E:k+1-h=k-h+1:=by have:=mem_range.mp H;omega
  rw [E,pow_succ]
  ring

theorem polyBasis_eval(a:ℕ→ℝ)(k:ℕ){t:ℝ}(T:0 < t):
    (polyBasis a k).eval t=(1+t)^(k+4)*(∑h∈range (k+1),a h*D h t):=by
  rw [polyBasis,Polynomial.eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro h H
  simp only [eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one,dnum,eval_sub]
  unfold D
  rw [num_exact h 1 3 T.le,num_exact h 2 3 T.le]
  have E:k+4=k-h+(4+h):=by have:=mem_range.mp H;omega
  rw [E,pow_add]
  field_simp [show 1+t≠0 by positivity] <;>ring

theorem polyBasis_injective(a:ℕ→ℝ)(k:ℕ)(H:polyBasis a k=0):
    ∀h:ℕ,h ≤ k→a h=0:=by
  induction k with
  | zero=>
    intro h F
    have E:h=0:=by omega
    subst h
    rw [polyBasis_zero] at H
    have J:=congrArg (eval (-1:ℝ)) H
    simp only [eval_mul,eval_C,eval_zero] at J
    exact (mul_eq_zero.mp J).resolve_right (dnum_neg_ne 0)
  | succ k ih=>
    rw [polyBasis_succ] at H
    have J:=congrArg (eval (-1:ℝ)) H
    simp only [eval_add,eval_mul,eval_X,eval_one,neg_add_cancel,zero_mul,zero_add,
      eval_C,eval_zero] at J
    have A:a (k+1)=0:=(mul_eq_zero.mp J).resolve_right (dnum_neg_ne _)
    rw [A,C_0,zero_mul,add_zero] at H
    have B:polyBasis a k=0:=(mul_eq_zero.mp H).resolve_left (by
      intro E
      have F:=congrArg (eval (0:ℝ)) E
      norm_num at F)
    intro h F
    by_cases E:h=k+1
    · rw [E];exact A
    · exact ih B h (by omega)

theorem finite_basis_injective(a:ℕ→ℝ)(k:ℕ)
    (H:∀t:ℝ,0 < t→(∑h∈range (k+1),a h*D h t)=0):
    ∀h:ℕ,h ≤ k→a h=0:=by
  have J:polyBasis a k=0:=by
    apply Polynomial.eq_of_infinite_eval_eq
    let f:ℕ→ℝ:=fun j↦j+1
    have M:Function.Injective f:=by
      intro a b E
      unfold f at E
      exact_mod_cast (add_right_cancel E : (a:ℝ)=(b:ℝ))
    apply (Set.infinite_range_of_injective M).mono
    rintro t ⟨j,rfl⟩
    have T:0<f j:=by unfold f; positivity
    change (polyBasis a k).eval (f j)=(0:ℝ[X]).eval (f j)
    rw [polyBasis_eval a k T,H (f j) T,mul_zero,eval_zero]
  exact polyBasis_injective a k J
#print axioms finite_basis_injective
end AdS5CFT4.Localization.GapBorel
