import AdS5CFT4.Localization.DefectTopGramLimit
/-! # Actual identification of a limiting monic orthogonal family
Use finite degree descent to expand lower-degree test polynomials.
This verifies the lower-monomial equations needed by the measured
Gram inverse, not just orthogonality of the candidate family itself. -/
open Polynomial
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional

structure BasisSpec(F:Functional)(B:ℕ→ℝ[X]):Prop where
  top : ∀n,(B n).coeff n=1
  high : ∀n k,n<k→(B n).coeff k=0
  orthogonal : ∀m n,m≠n→F (B m*B n)=0

theorem basis_lower(F:Functional)(B:ℕ→ℝ[X])(G:BasisSpec F B)(n d:ℕ):
    ∀q:ℝ[X],q.natDegree=d→d<n→F (q*B n)=0:=by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q Q H
    by_cases E:q=0
    · simp [E]
    let remainderPoly : ℝ[X] :=q-C (q.coeff d)*B d
    have R : ∀ (k : ℕ), d ≤ k → (remainderPoly : ℝ[X]).coeff k = 0:=by
      intro k K
      by_cases T:k=d
      · subst k;simp [remainderPoly,coeff_sub,coeff_C_mul,G.top d]
      · have A:d<k:=by omega
        dsimp only [remainderPoly]
        rw [coeff_sub,coeff_C_mul,G.high d k A,coeff_eq_zero_of_natDegree_lt (by rw [Q];exact A),mul_zero,sub_zero]
    have Z:F (remainderPoly*B n)=0:=by
      by_cases K:remainderPoly=0
      · simp [K]
      · have W:remainderPoly.natDegree<d:=by
          by_contra! L
          exact (leadingCoeff_ne_zero.mpr K) (by simpa only [coeff_natDegree] using R _ L)
        exact ih remainderPoly.natDegree W remainderPoly rfl (W.trans H)
    rw [show q=remainderPoly+C (q.coeff d)*B d by unfold remainderPoly;ring,add_mul,map_add,←Polynomial.smul_eq_C_mul,
      smul_mul_assoc,map_smul,G.orthogonal d n H.ne,Z,smul_zero,add_zero]

theorem primary_basis(F:Functional)(P:Positive F)(B:ℕ→ℝ[X])(G:BasisSpec F B)(n:ℕ):
    primary F n=B n:=by
  apply Eq.symm
  exact unique_primary F P n (B n) (G.top n) (G.high n)
    (fun i↦basis_lower F B G n i.val _ (by simp) i.isLt)

theorem gaussian_spec:BasisSpec gaussian hermiteR:=by
  constructor
  · intro n
    calc
      (hermiteR n).coeff n = (hermiteR n).coeff (hermiteR n).natDegree := congrArg ((fun k : ℕ ↦ (hermiteR n).coeff k)) (hermiteR_natDegree n).symm
      _ = 1 := (hermiteR_monic n).coeff_natDegree
  · intro n k H
    exact coeff_eq_zero_of_natDegree_lt (by rw [hermiteR_natDegree];exact H)
  · intro m n H
    change hermiteGram m n 0=0
    rw [hermiteGram_zero_source,if_neg H]

theorem gaussian_primary(n:ℕ):primary gaussian n=hermiteR n:=
  primary_basis gaussian (fun _ P↦gaussian_positive P) hermiteR gaussian_spec n

theorem gaussian_norm(n:ℕ):norm gaussian n=n.factorial:=by
  unfold norm
  rw [gaussian_primary,pow_two]
  change hermiteGram n n 0=_
  simp [hermiteGram_zero_source]

#print axioms basis_lower
#print axioms gaussian_primary
end AdS5CFT4.Localization.DefectTopFunctional
