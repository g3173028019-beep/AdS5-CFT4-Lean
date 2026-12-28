import AdS5CFT4.Localization.DefectTopJacobi
/-! Exact finite-L measured three-term recursion for all charges.
The candidate next polynomial satisfies every lower-monomial equation
using the neighboring measured matrix elements, hence must equal the
actual Gram-inverse primary. -/
open Polynomial
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional

theorem primary_orthogonal(F:Functional)(P:Positive F)(n j:ℕ)(H:n≠j):
    F (primary F n*primary F j)=0:=by
  by_cases K:n<j
  · apply orthogonal_to_lower F P j
    rwa [primary_degree]
  · rw [mul_comm]
    apply orthogonal_to_lower F P n
    rw [primary_degree];omega

theorem primary_pair(F:Functional)(P:Positive F)(n j:ℕ):F (primary F n*primary F j)=
    if n=j then norm F n else 0:=by
  by_cases H:n=j
  · subst j
    rw [if_pos rfl,norm,pow_two]
  · exact (primary_orthogonal F P n j H).trans (if_neg H).symm

theorem lower_annihilated(F A:Functional)(n:ℕ)(H:∀j<n,A (primary F j)=0)(d:ℕ):
    ∀p:ℝ[X],p.natDegree=d→d<n→A p=0:=by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p Q D
    by_cases P:p=0
    · simp [P]
    let q:ℝ[X]:=p-C (p.coeff d)*primary F d
    have Z:∀k:ℕ,d≤k→(q:ℝ[X]).coeff k=0:=by
      intro k K
      by_cases E:k=d
      · subst k
        dsimp only [q]
        rw [coeff_sub,coeff_C_mul,primary_top,mul_one,sub_self]
      · have J:d<k:=by omega
        dsimp only [q]
        rw [coeff_sub,coeff_C_mul,primary_high F d k J,coeff_eq_zero_of_natDegree_lt (by rwa [Q]),mul_zero,sub_zero]
    have R:A q=0:=by
      by_cases J:q=0
      · simp [J]
      · have K:q.natDegree<d:=by
          by_contra! K
          exact (leadingCoeff_ne_zero.mpr J) (by simpa only [coeff_natDegree] using Z _ K)
        exact ih q.natDegree K q rfl (K.trans D)
    rw [show p=q+C (p.coeff d)*primary F d by unfold q;ring,map_add,←Polynomial.smul_eq_C_mul,map_smul,H d D,smul_zero,R,zero_add]

theorem primary_recurrence{L t:ℝ}(H:0<L)(T:0<t)(n:ℕ):
    primary (E L t) (n+2)=X*primary (E L t) (n+1)-
      C (norm (E L t) (n+1)/norm (E L t) n)*primary (E L t) n:=by
  let F:=E L t
  have P:Positive F:=fun _ Q↦E_positive H T Q
  let a:=norm F (n+1)/norm F n
  let q:ℝ[X]:=X*primary F (n+1)-C a*primary F n
  have Q:∀j<n+2,F (primary F j*q)=0:=by
    intro j J
    have A:F (primary F j*q)=linearMoment F (n+1) j-a*F (primary F n*primary F j):=by
      dsimp only [q,linearMoment]
      rw [mul_sub,map_sub,show primary F j*(X*primary F (n+1))=X*primary F (n+1)*primary F j by ring,
        show primary F j*(C a*primary F n)=C a*(primary F n*primary F j) by ring,
        ←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
    rw [A,actual_linear L t H T (n+1) j,primary_pair F P,if_neg (by omega:j≠n+1+1)]
    by_cases K:j=n
    · subst j
      rw [if_pos rfl,if_pos rfl]
      unfold a
      field_simp [(norm_pos F P n).ne']
      exact sub_self _
    · rw [if_neg (by omega:n+1≠j+1),if_neg (by omega:n≠j),mul_zero,sub_zero]
  let A:Functional:=
    { toFun:=fun p↦F (p*q)
      map_add':=fun p r↦by rw [add_mul,map_add]
      map_smul':=fun c p↦by rw [smul_mul_assoc,map_smul];rfl }
  change primary F (n+2)=q
  apply Eq.symm
  apply unique_primary F P (n+2) q
  · dsimp only [q]
    rw [coeff_sub,coeff_X_mul,primary_top,coeff_C_mul,primary_high F n (n+2) (by omega),mul_zero,sub_zero]
  · intro j J
    dsimp only [q]
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_mul (primary_ne F (n+1)),primary_degree];omega),
      coeff_C_mul,primary_high F n j (by omega),mul_zero,sub_zero]
  · intro i
    exact lower_annihilated F A (n+2) Q i.val (X^i.val) (by simp) i.isLt

#print axioms primary_recurrence
end AdS5CFT4.Localization.DefectTopFunctional
