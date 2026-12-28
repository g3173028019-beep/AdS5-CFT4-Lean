import AdS5CFT4.Perturbative.QSCHahnGaudinBaxterRows
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
/-! # Actual lower Hahn eigenbasis evaluated at all physical spin-S roots.
Lagrange interpolation in omitted-root polynomials and invertible
evaluation follow from the proved real simple roots and monic
degree-j Hahn polynomials. No assumption of an eigenbasis of the
Gaudin matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset Polynomial Matrix
open scoped BigOperators

def rootW(n:ℕ)(j:Fin n):ℂ:=omitQ n j (rootC n j)
def lowerEval(n:ℕ):Matrix (Fin n) (Fin n) ℂ:=fun i j=>mQ j.val (rootC n i)
def lowerCoeff(n:ℕ):Matrix (Fin n) (Fin n) ℂ:=fun i j=>(jacPolyC j.val).coeff i.val

theorem jacValue_mQ(n:ℕ)(z:ℂ):jacValue n z=mQ n z:=by
  apply mul_left_cancel₀ (jacScale_ne n)
  rw [←q_jacobi,q_ordered_product]
  rfl

theorem jacPoly_eval_mQ(n:ℕ)(z:ℂ):(jacPolyC n).eval z=mQ n z:=by
  rw [jacPolyC_eval,jacValue_mQ]

theorem lagrange_omit_eval(n:ℕ)(j:Fin n)(z:ℂ):
    (Lagrange.basis univ (rootC n) j).eval z=omitQ n j z/rootW n j:=by
  simp only [Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,eval_C,eval_sub,eval_X]
  rw [prod_mul_distrib,prod_inv_distrib]
  simp only [rootW,omitQ,div_eq_mul_inv]
  ring

theorem lower_interpolate(n:ℕ)(j:Fin n)(z:ℂ):
    mQ j.val z=∑k:Fin n,(omitQ n k z)*(lowerEval n k j/rootW n k):=by
  have P:(jacPolyC j.val).degree < (univ:Finset (Fin n)).card:=by
    rw [degree_eq_natDegree (jacPolyC_ne _),jacPolyC_degree,card_univ,Fintype.card_fin]
    exact_mod_cast j.isLt
  have E:=congrArg (fun p:Polynomial ℂ=>p.eval z) (Lagrange.eq_interpolate (rootC_inj n).injOn P)
  change (jacPolyC j.val).eval z= (∑k:Fin n,C ((jacPolyC j.val).eval (rootC n k))*Lagrange.basis univ (rootC n) k).eval z at E
  rw [jacPoly_eval_mQ] at E
  change mQ j.val z=(Polynomial.evalRingHom z) (∑k:Fin n,C ((jacPolyC j.val).eval (rootC n k))*Lagrange.basis univ (rootC n) k) at E
  rw [map_sum] at E
  rw [E]
  refine sum_congr rfl fun k _=>?_
  change (C ((jacPolyC j.val).eval (rootC n k))*Lagrange.basis univ (rootC n) k).eval z=_
  rw [eval_mul,eval_C,jacPoly_eval_mQ,lagrange_omit_eval]
  unfold lowerEval
  ring

theorem lowerEval_coeff(n:ℕ):lowerEval n=Matrix.vandermonde (rootC n)*lowerCoeff n:=by
  ext i j
  have E: (jacPolyC j.val).natDegree < n:=by rw [jacPolyC_degree];exact j.isLt
  have H:=Polynomial.eval_eq_sum_range' E (rootC n i)
  rw [jacPoly_eval_mQ,←Fin.sum_univ_eq_sum_range] at H
  simp only [lowerEval,Matrix.mul_apply,Matrix.vandermonde,Matrix.of_apply,lowerCoeff]
  rw [H]
  exact sum_congr rfl (fun k _=>mul_comm _ _)

theorem lowerCoeff_det(n:ℕ):(lowerCoeff n).det=1:=by
  rw [Matrix.det_of_isUpperTriangular]
  · apply prod_eq_one
    intro i _
    change (jacPolyC i.val).coeff i.val=1
    have E:=jacPolyC_monic i.val
    change (jacPolyC i.val).coeff (jacPolyC i.val).natDegree=1 at E
    rwa [jacPolyC_degree] at E
  · intro i j H
    apply coeff_eq_zero_of_natDegree_lt
    rw [jacPolyC_degree]
    exact H

theorem lowerEval_det_ne(n:ℕ):(lowerEval n).det≠0:=by
  rw [lowerEval_coeff,Matrix.det_mul,lowerCoeff_det,mul_one]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (rootC_inj n)
end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.lower_interpolate
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.lowerEval_det_ne
