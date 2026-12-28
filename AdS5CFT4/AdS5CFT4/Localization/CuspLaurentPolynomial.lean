import AdS5CFT4.Localization.CuspLaurentSpan
import Mathlib.Algebra.Polynomial.Monic
/-! Explicit coefficient conversion from the genuine monic
localization polynomial p(X) to the Laurent basis on z.
Multiplying by z^L turns p(g(z-z⁻¹)) into an ordinary polynomial
of degree≤2L. Its highest coefficient is exactly g^L for monic
p of degree L, so the comparison with the QSC determinant is
proved at arbitrary finite charge, not only L=1. -/
noncomputable section
open Complex Polynomial Finset
namespace AdS5CFT4.Localization.CuspLaurent
open SchurGas
def liftTerm(g:ℝ)(L:ℕ)(p:Polynomial ℂ)(k:ℕ):Polynomial ℂ:=
    C (p.coeff k*(g:ℂ)^k)*X^(L-k)*(X^2-1)^k
def lift(g:ℝ)(L:ℕ)(p:Polynomial ℂ):Polynomial ℂ:=∑k∈range (L+1),liftTerm g L p k
lemma square_sub_deg:((X:Polynomial ℂ)^2-1).natDegree=2:=by
  simpa only [C_1] using (natDegree_X_pow_sub_C (R:=ℂ) (n:=2) 1)
lemma term_degree(g:ℝ)(L:ℕ)(p:Polynomial ℂ){k:ℕ}(K:k≤L):
    (liftTerm g L p k).natDegree≤L+k:=by
  unfold liftTerm
  have H:((X:Polynomial ℂ)^(L-k)).natDegree=L-k:=natDegree_X_pow _
  have R:(((X:Polynomial ℂ)^2-1)^k).natDegree≤k*2:=natDegree_pow_le_of_le k square_sub_deg.le
  calc _≤(C (p.coeff k*(g:ℂ)^k)*X^(L-k)).natDegree+
      (((X:Polynomial ℂ)^2-1)^k).natDegree:=natDegree_mul_le
       _≤(L-k)+k*2:=add_le_add ((natDegree_C_mul_le _ _).trans_eq H) R
       _=_:=by omega
lemma lift_degree(g:ℝ)(L:ℕ)(p:Polynomial ℂ):(lift g L p).natDegree≤2*L:=by
  unfold lift
  apply natDegree_sum_le_of_forall_le
  intro k K
  have H:k≤L:=by simpa using K
  exact (term_degree g L p H).trans (by omega)
lemma lift_leading{g:ℝ}(L:ℕ)(p:Polynomial ℂ)(P:p.coeff L=1):
    (lift g L p).coeff (2*L)=(g:ℂ)^L:=by
  unfold lift
  rw [finsetSum_coeff,sum_eq_single L]
  · unfold liftTerm
    rw [P,one_mul,Nat.sub_self,pow_zero,mul_one,coeff_C_mul]
    have Q:Monic (((X:Polynomial ℂ)^2-1)^L):=(monic_X_pow_sub_one (by decide:(2:ℕ)≠0)).pow L
    have D:(((X:Polynomial ℂ)^2-1)^L).natDegree=2*L:=by rw [natDegree_pow,square_sub_deg];omega
    rw [←D,Q.coeff_natDegree,mul_one]
  · intro k K N
    have H:k<L:=by simp at K;omega
    exact coeff_eq_zero_of_natDegree_lt ((term_degree g L p H.le).trans_lt (by omega))
  · simp
lemma char_pow_one(u:ℝ)(n:ℕ):char (n:ℤ) u=(char 1 u)^n:=by
  induction n with
  | zero=>simp [char_zero]
  | succ n ih=>rw [Nat.cast_succ,char_add,ih,pow_succ]
theorem actual_lift_eval(g:ℝ)(L:ℕ)(p:Polynomial ℂ)(D:p.natDegree≤L)(u:ℝ):
    (lift g L p).eval (char 1 u)=char (L:ℤ) u*p.eval (variableX g u):=by
  unfold lift
  rw [eval_finsetSum,eval_eq_sum_range' (by omega:p.natDegree<L+1),mul_sum]
  apply sum_congr rfl
  intro k K
  have H:k≤L:=by simpa using K
  unfold liftTerm variableX minusWave
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one,char_pow_one]
  have R:char 1 u^2-1=char 1 u*(char 1 u-char (-1) u):=by
    rw [mul_sub,char_prod_inverse]
    ring
  rw [R,mul_pow,mul_pow]
  have E:(char 1 u)^(L-k)*char 1 u^k=(char 1 u)^L:=by rw [←pow_add,Nat.sub_add_cancel H]
  linear_combination (p.coeff k*(g:ℂ)^k*(char 1 u-char (-1) u)^k)*E
def localCoeff(g:ℝ)(L:ℕ)(p:Polynomial ℂ)(j:Fin (2*L+1)):ℂ:=(lift g L p).coeff j.val
theorem local_laurent(g:ℝ)(L:ℕ)(p:Polynomial ℂ)(D:p.natDegree≤L)(u:ℝ):
    p.eval (variableX g u)=∑j:Fin (2*L+1),localCoeff g L p j*char ((j.val:ℤ)-L) u:=by
  have E:=actual_lift_eval g L p D u
  have F:(lift g L p).natDegree<2*L+1:=by have H:=lift_degree g L p;omega
  rw [eval_eq_sum_range' F,←Fin.sum_univ_eq_sum_range] at E
  have K:char (-(L:ℤ)) u*char (L:ℤ) u=1:=by rw [←char_add,neg_add_cancel,char_zero]
  calc _=char (-(L:ℤ)) u*(char (L:ℤ) u*p.eval (variableX g u)):=by rw [←mul_assoc,K,one_mul]
       _=_:=by
        rw [←E,mul_sum]
        apply sum_congr rfl
        intro j _
        unfold localCoeff
        rw [←char_pow_one,show ((j.val:ℤ)-L)=-(L:ℤ)+j.val by ring,char_add]
        ring
#print axioms lift_leading
#print axioms local_laurent
end AdS5CFT4.Localization.CuspLaurent
