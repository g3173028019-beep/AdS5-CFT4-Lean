import AdS5CFT4.Localization.AnnularPolynomialMeasure
/-! The Chebyshev-normalized real traces 2 T_m(M/2) diagonalize the
genuine annular covariance at large N. The recurrence defines the
actual polynomial in M's eigenvalues; its Laurent image is derived
from the independent ring substitution. Positive modes have variance
m, cross modes vanish. This is not a claim of joint Gaussianity or
a holomorphic protected local-correlator identity. -/
noncomputable section
open Finset Filter Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.Annular

def cheb:ℕ→ℝ[X]
| 0=>2
| 1=>X
| n+2=>X*cheb (n+1)-cheb n

theorem cheb_degree:∀n:ℕ,(cheb n).natDegree≤n
| 0=>by simp [cheb]
| 1=>by simp [cheb]
| n+2=>by
  rw [cheb]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_mul_le (p:=X)).trans (by simp only [natDegree_X];have:=cheb_degree (n+1);omega)
  · exact (cheb_degree n).trans (by omega)

theorem cheb_laurent:∀n:ℕ,(cheb n).eval₂ LaurentPolynomial.C circleVariable=
    LaurentPolynomial.T (n:ℤ)+LaurentPolynomial.T (-(n:ℤ))
| 0=>by simp [cheb,LaurentPolynomial.T_zero] <;>norm_num
| 1=>by simp [cheb,circleVariable]
| n+2=>by
  rw [cheb,eval₂_sub,eval₂_mul,eval₂_X,cheb_laurent (n+1),cheb_laurent n]
  unfold circleVariable
  rw [mul_add,add_mul,add_mul]
  simp_rw [←LaurentPolynomial.T_add]
  push_cast
  rw [show (1:ℤ)+(↑n+1)=↑n+2 by ring,
      show (-1:ℤ)+(↑n+1)=↑n by ring,
      show (1:ℤ)+(-(↑n+1))= -↑n by ring,
      show (-1:ℤ)+(-(↑n+1))= -(↑n+2) by ring]
  ring

theorem actual_cheb_polynomial(D m:ℕ)(H:m < D)(x:ℝ):
    polynomialTest D (cheb m).coeff x=(cheb m).eval x:=by
  exact (eval_eq_sum_range' ((cheb_degree m).trans_lt H) x).symm

theorem actual_cheb_laurent(D m:ℕ)(H:m < D):
    polynomialLaurent D (cheb m).coeff=
      LaurentPolynomial.T (m:ℤ)+LaurentPolynomial.T (-(m:ℤ)):=by
  rw [←cheb_laurent m]
  exact (eval₂_eq_sum_range' LaurentPolynomial.C ((cheb_degree m).trans_lt H) circleVariable).symm

theorem cheb_positive_mode(D m k:ℕ)(H:m < D):
    (polynomialLaurent D (cheb m).coeff).coeff (k+1:ℕ)=if k+1=m then 1 else 0:=by
  rw [actual_cheb_laurent D m H,AddMonoidAlgebra.coeff_add]
  change (LaurentPolynomial.T (m:ℤ):LaurentPolynomial ℝ).coeff (k+1:ℕ)+
      (LaurentPolynomial.T (-(m:ℤ)):LaurentPolynomial ℝ).coeff (k+1:ℕ)=_
  unfold LaurentPolynomial.T
  simp only [AddMonoidAlgebra.coeff_single_apply]
  have Hneg:-(m:ℤ)≠↑(k+1):=by omega
  rw [if_neg Hneg,add_zero]
  by_cases E:k+1=m
  · simp [E]
  · have Q:(m:ℤ)≠↑(k+1):=by omega
    rw [if_neg Q,if_neg E]

theorem diagonal_cheb_sum(D m n:ℕ)(M:0 < m)(MD:m < D)(ND:n < D):
    (∑k∈range D,((k:ℝ)+1)*(polynomialLaurent D (cheb m).coeff).coeff (k+1:ℕ)*
      (polynomialLaurent D (cheb n).coeff).coeff (k+1:ℕ))=if m=n then (m:ℝ) else 0:=by
  simp_rw [cheb_positive_mode D m _ MD,cheb_positive_mode D n _ ND]
  by_cases E:m=n
  · subst n
    rw [if_pos rfl,sum_eq_single (m-1)]
    · have K:m-1+1=m:=by omega
      rw [if_pos K]
      simp only [mul_one]
      exact_mod_cast K
    · intro k K J
      have Q:k+1≠m:=by omega
      simp [Q]
    · intro H
      exfalso
      exact H (mem_range.mpr (by omega))
  · rw [if_neg E]
    apply sum_eq_zero
    intro k _
    by_cases H:k+1=m
    · rw [if_pos H,if_neg (by omega),mul_zero]
    · rw [if_neg H,mul_zero,zero_mul]

theorem cheb_connected_limit(D m n:ℕ)(M:0 < m)(MD:m < D)(ND:n < D):
    Tendsto (fun N:ℕ↦polynomialConnected N D (cheb m).coeff (cheb n).coeff) atTop
      (𝓝 (if m=n then (m:ℝ) else 0)):=by
  rw [←diagonal_cheb_sum D m n M MD ND]
  exact polynomial_annular_limit D (cheb m).coeff (cheb n).coeff

#print axioms cheb_connected_limit
#print axioms actual_cheb_polynomial
end AdS5CFT4.Localization.Annular
