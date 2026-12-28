import AdS5CFT4.SUSY.FiniteColorRescaledTrace
import AdS5CFT4.SUSY.GluonFiniteSpectrum
import AdS5CFT4.SUSY.SL2FiniteSpinTwoProbe
import AdS5CFT4.SUSY.SL2FiniteRankTwoQuotient
/-! The physical gluonic primary basis differs from the old
scalar one by an invertible actual coordinate scaling of the
second derivative. Consequently the previous genuine rank
probes and exact rank-two quotient transport, rather than
counting spurious roots of a four-label matrix at N=2. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.GluonCollinear
open SL2Finite
open FiniteColorWeighted (rescale rescale_smul rescale_leftInverse rescale_T4 rescale_T22)
set_option backward.isDefEq.respectTransparency false
def jetChange(a:Fin 3):ℂ:=if a=2 then 3/2 else 1
lemma jetChange_ne(a:Fin 3):jetChange a≠0:=by unfold jetChange;split_ifs<;>norm_num
lemma rescale_P1(N:ℕ):rescale jetChange (P1 N)=(1/2:ℂ) • Q1 N:=by
 simp only [P1,Q1,SA,SB,map_sub,rescale_T4]
 norm_num [jetChange]
 module
lemma rescale_P2(N:ℕ):rescale jetChange (P2 N)=Q2 N:=by
 simp only [P2,Q2,SB,SC,map_sub,rescale_T4]
 norm_num [jetChange]
lemma rescale_P3(N:ℕ):rescale jetChange (P3 N)=(1/2:ℂ) • Q3 N:=by
 simp only [P3,Q3,DA,DB,map_sub,rescale_T22]
 norm_num [jetChange]
 module
lemma rescale_P4(N:ℕ):rescale jetChange (P4 N)=Q4 N:=by
 simp only [P4,Q4,DB,DC,map_sub,rescale_T22]
 norm_num [jetChange]
def gStates(N:ℕ):Fin 4→Poly 3 N:=![Q1 N,Q2 N,Q3 N,Q4 N]
def gSpan(N:ℕ)(v:Fin 4→ℂ):Poly 3 N:=∑i,v i • gStates N i
def coeffChange(v:Fin 4→ℂ):Fin 4→ℂ:=fun i=>if i=0∨i=2 then 2*v i else v i
lemma change_read(N:ℕ)(v:Fin 4→ℂ):
 rescale jetChange (spanRead N (coeffChange v))=gSpan N v:=by
 unfold spanRead gSpan
 simp only [map_sum,rescale_smul]
 apply Finset.sum_congr rfl;intro i _
 fin_cases i<;>norm_num [states,gStates,coeffChange,rescale_P1,rescale_P2,rescale_P3,rescale_P4,smul_smul]
 <;>module
theorem actual_primary_independence{N:ℕ}(hN:4≤N)(v:Fin 4→ℂ)(H:gSpan N v=0):v=0:=by
 rw [←change_read] at H
 have E:spanRead N (coeffChange v)=0:=by rw [←rescale_leftInverse jetChange jetChange_ne (spanRead N (coeffChange v)),H,map_zero]
 have V:=actual_four_independent hN _ E
 funext i
 have Q:=congrFun V i
 unfold coeffChange at Q
 split_ifs at Q<;>simp_all
theorem rank_two_kernel_gluon(v:Fin 4→ℂ):
 gSpan 2 v=0 ↔ v 0/2+v 2=0∧v 1+v 3=0:=by
 rw [←change_read]
 have H:rescale jetChange (spanRead 2 (coeffChange v))=0 ↔ spanRead 2 (coeffChange v)=0:=by
   constructor
   · intro H;rw [←rescale_leftInverse jetChange jetChange_ne (spanRead 2 (coeffChange v)),H,map_zero]
   · intro H;rw [H,map_zero]
 rw [H,rank_two_kernel]
 norm_num [coeffChange]
 intro _
 constructor
 · intro a;linear_combination a/2
 · intro a;linear_combination 2*a
lemma rank_two_Q1:Q1 2=(1/2:ℂ) • Q3 2:=by
 have H:=congrArg (rescale (N:=2) jetChange) rank_two_relations.1
 rw [rescale_P1,rescale_smul,rescale_P3] at H
 have E:=congrArg (fun F:Poly 3 2=>(2:ℂ) • F) H
 norm_num [smul_smul] at E ⊢
 exact E
lemma rank_two_Q2:Q2 2=Q4 2:=by
 have H:=congrArg (rescale (N:=2) jetChange) rank_two_relations.2
 rw [rescale_P2,rescale_P4] at H
 exact H
theorem rank_two_independent_gluon(a b:ℂ)(H:a • Q3 2+b • Q4 2=0):a=0∧b=0:=by
 have V:= (rank_two_kernel_gluon ![(0:ℂ),0,a,b]).1 (by simpa [gSpan,gStates,Fin.sum_univ_four] using H)
 simpa using V
theorem rank_two_H3:Hg (Q3 2)=(43/3:ℂ) • Q3 2-(14/3:ℂ) • Q4 2:=by
 rw [Hg_Q3 (by decide),rank_two_Q2]
 norm_num
 module
theorem rank_two_H4:Hg (Q4 2)=-(2/3:ℂ) • Q3 2+(40/3:ℂ) • Q4 2:=by
 rw [Hg_Q4 (by decide),rank_two_Q2]
 norm_num
 module
def rankTwoLight:Poly 3 2:=(2:ℂ) • Q3 2+(7:ℂ) • Q4 2
def rankTwoHeavy:Poly 3 2:=Q3 2-(2:ℂ) • Q4 2
theorem rank_two_actual_eigen:
 rankTwoLight≠0∧rankTwoHeavy≠0∧Hg rankTwoLight=(12:ℂ) • rankTwoLight∧Hg rankTwoHeavy=(47/3:ℂ) • rankTwoHeavy:=by
 refine ⟨?_,?_,?_,?_⟩
 · intro H;have E:=rank_two_independent_gluon 2 7 H;norm_num at E
 · intro H
   have E:((1:ℂ) • Q3 2+(-2:ℂ) • Q4 2)=0:=by simpa [rankTwoHeavy,neg_smul,sub_eq_add_neg] using H
   have Z:=rank_two_independent_gluon 1 (-2) E;norm_num at Z
 · rw [rankTwoLight,Hg_add,Hg_scale,Hg_scale,rank_two_H3,rank_two_H4];module
 · rw [rankTwoHeavy,Hg_sub,Hg_scale,rank_two_H3,rank_two_H4];module
#print axioms actual_primary_independence
#print axioms rank_two_kernel_gluon
#print axioms rank_two_actual_eigen
end AdS5CFT4.SUSY.GluonCollinear
