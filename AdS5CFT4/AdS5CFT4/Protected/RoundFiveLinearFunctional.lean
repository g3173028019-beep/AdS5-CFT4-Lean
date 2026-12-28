import AdS5CFT4.Protected.MixedKKMeasuredMetric
/-! Homogeneous polynomial linear functionals are determined by all
powers of Cartesian linear forms. A literal polynomial coefficient
read, not an assumed spanning statement. This will allow the actual
sphere moment identity of arbitrary homogeneous polynomials to be
recovered from the independently measured pure linear powers. -/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive.GeneralMoment
open KK.Polarization RoundFive MvPolynomial Finset
open scoped Classical
abbrev MPoly:=MvPolynomial Axis P
def shapeP:MPoly:=∑i:Axis,MvPolynomial.C (X i:P)*MvPolynomial.X i
def applyL(L:P→ₗ[ℂ]ℂ)(F:MPoly):P:=AddMonoidAlgebra.map L.toAddMonoidHom F
lemma applyL_coeff(L:P→ₗ[ℂ]ℂ)(F:MPoly)(d:Axis→₀ℕ):
 (applyL L F).coeff d=L (F.coeff d):=rfl
lemma applyL_add(L:P→ₗ[ℂ]ℂ)(F G:MPoly):applyL L (F+G)=applyL L F+applyL L G:=by
 exact AddMonoidAlgebra.map_add _ _ _
lemma applyL_mono(L:P→ₗ[ℂ]ℂ)(c:P)(d:Axis→₀ℕ):applyL L (monomial d c)=monomial d (L c):=
 AddMonoidAlgebra.map_single _ _ _
lemma eval_applyL(L:P→ₗ[ℂ]ℂ)(F:MPoly)(v:Six):eval v (applyL L F)=L (eval (fun i=>C (v i)) F):=by
 induction F using MvPolynomial.induction_on' with
 | monomial d c=>
   rw [applyL_mono,eval_monomial,eval_monomial]
   have E:c*d.prod (fun i j=>(C (v i):P)^j)=C (d.prod (fun i j=>v i^j))*c:=by
     rw [map_finsuppProd];simp only [map_pow];ring
   rw [E,C_mul',map_smul,smul_eq_mul];ring
 | add a b ha hb=>rw [applyL_add,map_add,map_add,map_add,ha,hb]
lemma shape_eval(v:Six):eval (fun i=>C (v i)) shapeP=lin v:=by
 unfold shapeP lin;simp only [map_sum,map_mul,eval_C,eval_X];apply sum_congr rfl;intro i _;ring
lemma shape_coeff(k:ℕ)(d:Axis→₀ℕ)(h:∑i:Axis,d i=k):
 (shapeP^k).coeff d=(d.multinomial:P)*∏ i:Axis,(X i:P)^(d i):=by
 unfold shapeP
 rw [show (∑i:Axis,MvPolynomial.C (X i:P)*MvPolynomial.X i:MPoly)=∑i:Axis,(X i:P) • MvPolynomial.X i by simp [←MvPolynomial.C_mul'],
  MvPolynomial.coeff_linearCombination_X_pow_of_fintype,Finsupp.sum_fintype _ _ (fun _=>rfl),if_pos h,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
lemma prod_X(d:Axis→₀ℕ):(∏i:Axis,(X i:P)^d i)=monomial d 1:=by
 rw [←Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
 exact prod_X_pow_eq_monomial
lemma multinomial_pos(d:Axis→₀ℕ):0<d.multinomial:=by
 rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ d.support)]
 exact Nat.multinomial_pos _ _
/-- No appeal to an assumed span basis: the zero polynomial in the
external linear-form coefficients forces every coefficient of the
functional at degree k to vanish. -/
theorem linear_test_ext(L:P→ₗ[ℂ]ℂ)(k:ℕ)(h:∀v:Six,L (lin v^k)=0)(F:P)(HF:F.IsHomogeneous k):L F=0:=by
 have E:applyL L (shapeP^k)=0:=by
   apply MvPolynomial.funext;intro v
   rw [eval_applyL,map_pow,shape_eval,h,map_zero]
 have M(d:Axis→₀ℕ)(hd:∑i:Axis,d i=k):L (monomial d (1:ℂ))=0:=by
   have e:=congrArg (fun f:P=>f.coeff d) E
   rw [applyL_coeff,shape_coeff k d hd,prod_X] at e
   change _=0 at e
   rw [show (d.multinomial:P)=C (d.multinomial:ℂ) by simp,C_mul',map_smul,smul_eq_mul] at e
   have ne:((d.multinomial:ℕ):ℂ)≠0:=by exact_mod_cast (multinomial_pos d).ne'
   exact (mul_eq_zero.mp e).resolve_left ne
 rw [←F.support_sum_monomial_coeff,map_sum]
 apply sum_eq_zero;intro d hd
 have D':∑i:Axis,d i=k:=by
   have hh:=HF.degree_eq_sum_deg_support hd
   have E:=Finsupp.sum_fintype d (fun _ b=>b) (fun _=>rfl)
   change (∑ i∈d.support,d i)=∑ i:Axis,d i at E
   exact E.symm.trans hh.symm
 rw [show monomial d (F.coeff d)=F.coeff d • monomial d (1:ℂ) by rw [smul_monomial,smul_eq_mul,mul_one],map_smul,M d D',smul_zero]
end AdS5CFT4.Protected.RoundFive.GeneralMoment
#print axioms AdS5CFT4.Protected.RoundFive.GeneralMoment.linear_test_ext
