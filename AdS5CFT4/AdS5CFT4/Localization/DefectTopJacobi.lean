import AdS5CFT4.Localization.DefectTopParity
/-! # Actual adjacent-charge matrix elements in the finite-coupling Gram
Multiplication by the real charge-one primary is tridiagonal in the
whole orthogonal polynomial basis. The weights are the actual finite
measured positive Gram norms, not assumed Chebyshev or Hermite values. -/
open Real Polynomial
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional

def linearMoment(F:Functional)(n j:ℕ):ℝ:=F (X*primary F n*primary F j)
theorem linear_symm(F:Functional)(n j:ℕ):linearMoment F n j=linearMoment F j n:=by
  unfold linearMoment
  congr 1;ring

theorem linear_far(F:Functional)(P:Positive F)(n j:ℕ)(H:n+1<j):linearMoment F n j=0:=by
  unfold linearMoment
  apply orthogonal_to_lower F P j
  rwa [natDegree_X_mul (primary_ne F n),primary_degree]

theorem linear_adjacent(F:Functional)(P:Positive F)(n:ℕ):linearMoment F n (n+1)=norm F (n+1):=by
  let d:ℝ[X]:=X*primary F n-primary F (n+1)
  have Z:d.natDegree<n+1 ∨ d=0:=by
    by_cases D:d=0
    · exact Or.inr D
    · left
      by_contra! H
      have K:∀k:ℕ,n+1≤k→(d:ℝ[X]).coeff k=0:=by
        intro k K
        by_cases T:k=n+1
        · subst k
          dsimp only [d]
          rw [coeff_sub,coeff_X_mul,primary_top,primary_top,sub_self]
        · have W:n+1<k:=by omega
          dsimp only [d]
          rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_X_mul (primary_ne F n),primary_degree]),
            primary_high F (n+1) k W,sub_zero]
      exact (leadingCoeff_ne_zero.mpr D) (by simpa only [coeff_natDegree] using K _ H)
  have A:F (d*primary F (n+1))=0:=by
    rcases Z with Z|Z
    · exact orthogonal_to_lower F P _ Z
    · simp [Z]
  unfold linearMoment norm
  rw [pow_two]
  have W:X*primary F n=d+primary F (n+1):=by unfold d;ring
  rw [W,add_mul,map_add,A,zero_add]

theorem actual_linear(L t:ℝ)(H:0<L)(T:0<t)(n j:ℕ):
    linearMoment (E L t) n j=
      if j=n+1 then norm (E L t) j else if n=j+1 then norm (E L t) n else 0:=by
  have P:Positive (E L t):=fun _ Q↦E_positive H T Q
  by_cases A:j=n+1
  · subst j
    rw [if_pos rfl,linear_adjacent _ P]
  · rw [if_neg A]
    by_cases B:n=j+1
    · subst n
      rw [if_pos rfl,linear_symm,linear_adjacent _ P]
    · rw [if_neg B]
      rcases lt_trichotomy n j with C|C|C
      · exact linear_far _ P n j (by omega)
      · subst j
        exact diagonal_linear_zero H T n
      · rw [linear_symm]
        exact linear_far _ P j n (by omega)

theorem charge_one_three{L t:ℝ}(H:0<L)(T:0<t)(n j:ℕ):
    three (E L t) 1 n j=
      (if j=n+1 then norm (E L t) j else if n=j+1 then norm (E L t) n else 0)/
        sqrt (norm (E L t) 1*norm (E L t) n*norm (E L t) j):=by
  unfold three
  rw [primary_one H T]
  exact congrArg (fun x:ℝ↦x/sqrt (norm (E L t) 1*norm (E L t) n*norm (E L t) j))
    (actual_linear L t H T n j)

#print axioms linear_adjacent
#print axioms charge_one_three
end AdS5CFT4.Localization.DefectTopFunctional
