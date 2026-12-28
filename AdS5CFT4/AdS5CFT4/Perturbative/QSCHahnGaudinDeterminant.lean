import AdS5CFT4.Perturbative.QSCHahnGaudinEvaluation
import Mathlib.Data.Nat.Factorial.BigOperators
/-! # Exact all-spin Gaudin determinant from the actual Baxter spectrum.
The diagonal factors are genuine shifted Baxter values and actual
derivatives of its monic root polynomial. The eigenvalues come from
the independent lower-degree Baxter equations, not an assumed
Gaudin-Korepin norm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset Matrix
open scoped BigOperators

def lowerLambda(n:ℕ)(j:Fin n):ℂ:=(n:ℂ)*(n+1:ℂ)-(j.val:ℂ)*(j.val+1:ℂ)
def gaudinC(n:ℕ):Matrix (Fin n) (Fin n) ℂ:=(gaudinMatrix (rootOrder n)).map Complex.ofReal

theorem lower_baxter_eigen(n:ℕ)(j:Fin n)(z:ℂ):
    baxterD n (mQ j.val) z=lowerLambda n j*mQ j.val z:=by
  unfold baxterD transferT lowerLambda
  linear_combination mQ_baxter j.val z

theorem lower_baxter_root_expansion(n:ℕ)(i j:Fin n):
    baxterD n (mQ j.val) (rootC n i)=
      ∑k:Fin n,(I*rootA n i*(gaudinMatrix (rootOrder n) i k:ℂ))*(lowerEval n k j/rootW n k):=by
  unfold baxterD
  rw [lower_interpolate n j (rootC n i+I),lower_interpolate n j (rootC n i-I),
     lower_interpolate n j (rootC n i)]
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun k _=>?_
  rw [←actual_baxter_gaudin_row]
  unfold baxterD
  ring

theorem physical_gaudin_similarity(n:ℕ):
    diagonal (fun i=>I*rootA n i)*gaudinC n*diagonal (fun i=>(rootW n i)⁻¹)*lowerEval n=
      lowerEval n*diagonal (lowerLambda n):=by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_diagonal]
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,gaudinC,Matrix.map_apply]
  have E:=lower_baxter_eigen n j (rootC n i)
  rw [lower_baxter_root_expansion] at E
  change _=lowerLambda n j*lowerEval n i j at E
  calc
    _=∑k:Fin n,(I*rootA n i*(gaudinMatrix (rootOrder n) i k:ℂ))*(lowerEval n k j/rootW n k):=by
      refine sum_congr rfl fun k _=>?_
      ring
    _=lowerLambda n j*lowerEval n i j:=E
    _=_:=mul_comm _ _

theorem gaudinC_det(n:ℕ):(gaudinC n).det=((gaudinMatrix (rootOrder n)).det:ℂ):=by
  exact (Complex.ofRealHom.map_det _).symm

theorem lowerLambda_product(n:ℕ):(∏j:Fin n,lowerLambda n j)=((n+n).factorial:ℂ):=by
  have H:∀j:Fin n,lowerLambda n j=(((n-j.val)*(n+j.val+1):ℕ):ℂ):=by
    intro j
    unfold lowerLambda
    push_cast [Nat.cast_sub (Nat.le_of_lt j.isLt)]
    ring
  simp_rw [H]
  rw [←Nat.cast_prod]
  have J:=Fin.prod_univ_eq_prod_range (fun k:ℕ=>(n-k)*(n+k+1)) n
  have K:(∏j∈range n,(n-j)*(n+j+1))=(n+n).factorial:=by
    rw [prod_mul_distrib,←Nat.descFactorial_eq_prod_range,Nat.descFactorial_self]
    rw [Nat.factorial_eq_prod_range_add_one (n+n),prod_range_add,←Nat.factorial_eq_prod_range_add_one]
  exact_mod_cast J.trans K

theorem exact_gaudin_determinant(n:ℕ):
    ((gaudinMatrix (rootOrder n)).det:ℂ)=
      ((n+n).factorial:ℂ)*(∏j:Fin n,rootW n j)/(∏i:Fin n,I*rootA n i):=by
  have H:=congrArg Matrix.det (physical_gaudin_similarity n)
  simp only [Matrix.det_mul,Matrix.det_diagonal] at H
  have E:(∏i:Fin n,I*rootA n i)*(gaudinC n).det*(∏i:Fin n,(rootW n i)⁻¹)=
      ∏j:Fin n,lowerLambda n j:=by
    apply mul_right_cancel₀ (lowerEval_det_ne n)
    exact H.trans (mul_comm _ _)
  rw [lowerLambda_product,gaudinC_det,prod_inv_distrib] at E
  have W:(∏j:Fin n,rootW n j)≠0:=prod_ne_zero_iff.mpr fun j _=>omitQ_diag_ne n j
  have A:(∏i:Fin n,I*rootA n i)≠0:=prod_ne_zero_iff.mpr fun i _=>mul_ne_zero I_ne_zero (rootA_ne n i)
  rw [eq_div_iff A]
  rw [←div_eq_mul_inv] at E
  have F:=(div_eq_iff W).mp E
  linear_combination F
end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.physical_gaudin_similarity
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.exact_gaudin_determinant
