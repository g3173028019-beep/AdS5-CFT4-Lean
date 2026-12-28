import AdS5CFT4.SUSY.SchurBRSTSinglePairs
/-! Matter current single Wick pole in the same real matrix convention as
the previous central BRST residue. For q₁ R q₂, one nested contraction
gives S R and the other gives −R S. The adjoint matrices are row-indexed;
their commutator with this sign is exactly the Jacobi bracket. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset Matrix
def matterCurrent {D:ℕ}(R:Matrix (Fin D) (Fin D) ℝ)(q:Fin D→Fin 2→ℝ):ℝ:=
 ∑a,∑b,R a b*q a 0*q b 1
def posMatter {D:ℕ}(R S:Matrix (Fin D) (Fin D) ℝ)(q:Fin D→Fin 2→ℝ):ℝ:=
 ∑a,∑b,∑c,∑d,if a=d then R a b*S c d*q c 0*q b 1 else 0
def negMatter {D:ℕ}(R S:Matrix (Fin D) (Fin D) ℝ)(q:Fin D→Fin 2→ℝ):ℝ:=
 ∑a,∑d,∑b,∑c,if b=c then R a b*S c d*q a 0*q d 1 else 0
lemma reverse_sums {D:ℕ}(g:Fin D→Fin D→Fin D→ℝ):
 (∑a,∑b,∑c,g a b c)=(∑c,∑b,∑a,g a b c):=by
 calc _=(∑a,∑c,∑b,g a b c):=by apply sum_congr rfl;intro a _;rw [sum_comm]
      _=(∑c,∑a,∑b,g a b c):=sum_comm
      _=_:=by apply sum_congr rfl;intro c _;rw [sum_comm]
theorem actual_pos {D:ℕ}(R S:Matrix (Fin D) (Fin D) ℝ)(q:Fin D→Fin 2→ℝ):
 posMatter R S q=matterCurrent (S*R) q:=by
 unfold posMatter matterCurrent
 simp only [sum_ite_eq,mem_univ,if_true]
 rw [reverse_sums]
 simp_rw [Matrix.mul_apply,sum_mul]
 apply sum_congr rfl;intro c _
 apply sum_congr rfl;intro b _
 apply sum_congr rfl;intro a _;ring
theorem actual_neg {D:ℕ}(R S:Matrix (Fin D) (Fin D) ℝ)(q:Fin D→Fin 2→ℝ):
 negMatter R S q=matterCurrent (R*S) q:=by
 unfold negMatter matterCurrent
 simp only [sum_ite_eq,mem_univ,if_true,Matrix.mul_apply,sum_mul]
theorem actual_gauge_single {D:ℕ}(R S:Matrix (Fin D) (Fin D) ℝ)(q:Fin D→Fin 2→ℝ):
 posMatter R S q-negMatter R S q=matterCurrent (S*R-R*S) q:=by
 rw [actual_pos,actual_neg]
 unfold matterCurrent
 rw [←sum_sub_distrib]
 apply sum_congr rfl;intro a _
 rw [←sum_sub_distrib]
 apply sum_congr rfl;intro b _
 rw [Matrix.sub_apply];ring
theorem adjoint_matrices {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,F a b c= -F b a c)
 (Jac:∀i j k l,jj F i j k l+jj F j k i l+jj F k i j l=0)(i j:Fin D):
 adMat F j*adMat F i-adMat F i*adMat F j=∑c,F i j c • adMat F c:=by
 ext a b
 simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,adMat]
 have J:=Jac i j a b
 unfold jj at J
 rw [←sum_sub_distrib]
 have E(c:Fin D):F j a c*F i c b-F i a c*F j c b=
   -(F j a c*F c i b+F a i c*F c j b):=by
    rw [H i c b,H i a c,H j c b];ring
 simp_rw [E,sum_neg_distrib,sum_add_distrib]
 linarith
theorem actual_lie_current {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)
 (H:∀a b c,F a b c= -F b a c)
 (Jac:∀i j k l,jj F i j k l+jj F j k i l+jj F k i j l=0)
 (i j:Fin D)(q:Fin D→Fin 2→ℝ):
 posMatter (adMat F i) (adMat F j) q-negMatter (adMat F i) (adMat F j) q=
 ∑c,F i j c*matterCurrent (adMat F c) q:=by
 rw [actual_gauge_single,adjoint_matrices F H Jac]
 unfold matterCurrent
 simp_rw [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,sum_mul,mul_sum]
 rw [reverse_sums]
 apply sum_congr rfl;intro c _
 rw [sum_comm]
 apply sum_congr rfl;intro a _
 apply sum_congr rfl;intro b _;ring
theorem actual_su2_lie_current(i j:I)(q:I→Fin 2→ℝ):
 posMatter (adMat fstr i) (adMat fstr j) q-negMatter (adMat fstr i) (adMat fstr j) q=
 ∑c,fstr i j c*matterCurrent (adMat fstr c) q:=
 actual_lie_current fstr actual_adjoint_su2_skew actual_su2_jacobi i j q
#print axioms actual_gauge_single
#print axioms actual_lie_current
#print axioms actual_su2_lie_current
end AdS5CFT4.SUSY.Schur
