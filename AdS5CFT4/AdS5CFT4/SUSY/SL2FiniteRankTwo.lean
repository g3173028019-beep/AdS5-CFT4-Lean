import AdS5CFT4.SUSY.SL2FiniteSpinTwoProbe
/-! Rank two is genuinely different: the four-vector universal
trace coefficient matrix is not a faithful physical space.
Actual traceless 2×2 Cayley-Hamilton reduces it to two vectors.
In particular complex roots of the redundant coefficient
polynomial are not physical anomalous dimensions. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
abbrev R2:=Poly 3 2
lemma trace2diag(A:Mat 2 R2)(h:trace A=0):A 1 1= -(A 0 0):=by
 simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at h
 exact eq_neg_of_add_eq_zero_right h
lemma anti2(A B:Mat 2 R2)(h:trace A=0)(k:trace B=0):
 A*B+B*A=(trace (A*B)) • (1:Mat 2 R2):=by
 have E:=trace2diag A h
 have F:=trace2diag B k
 apply Matrix.ext
 intro i j
 fin_cases i<;>fin_cases j<;>simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,E,F]<;>ring
lemma square2(A:Mat 2 R2)(h:trace A=0):
 A*A=((1/2:ℂ) • trace (A*A)) • (1:Mat 2 R2):=by
 have E:=anti2 A A h h
 have K:(2:ℂ) • (A*A)=(trace (A*A)) • (1:Mat 2 R2):=by rw [two_smul,E]
 have F:=congrArg (fun U:Mat 2 R2=>(1/2:ℂ) • U) K
 rw [smul_smul] at F
 norm_num at F
 simpa only [smul_assoc] using F
lemma rank_two_sa:SA 2=(1/2:ℂ) • DA 2:=by
 unfold SA DA T4 T22 T2
 conv_lhs=>rw [square2 (S (0:Fin 3)) (S_trace (by decide) 0),smul_mul_assoc,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul]
 simp only [smul_eq_mul,smul_mul_assoc]
lemma rank_two_sb:SB 2=(1/2:ℂ) • DB 2:=by
 unfold SB DB T4 T22 T2
 conv_lhs=>rw [square2 (S (0:Fin 3)) (S_trace (by decide) 0),smul_mul_assoc,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul]
 simp only [smul_eq_mul,smul_mul_assoc]
set_option backward.isDefEq.respectTransparency true in
lemma trace_2x2_ABAB(A B:Mat 2 R2)(h:trace A=0)(k:trace B=0):
 trace (A*B*A*B)=trace (A*B)*trace (A*B)-trace (A*A*B*B):=by
 have H:trace (A*(A*B+B*A)*B)=trace (A*((trace (A*B)) • (1:Mat 2 R2))*B):=by rw [anti2 A B h k]
 simp only [mul_add,add_mul,Matrix.trace_add,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul,←mul_assoc] at H
 linear_combination H
lemma rank_two_sc:SC 2=DC 2-SB 2:=by
 exact trace_2x2_ABAB (S 0) (S 1) (S_trace (by decide) 0) (S_trace (by decide) 1)
theorem rank_two_relations:
 P1 2=(1/2:ℂ) • P3 2 ∧ P2 2=P4 2:=by
 rw [P1,P2,P3,P4,rank_two_sa,rank_two_sc,rank_two_sb]
 constructor <;>module
def heavy2:R2:=P3 2-P4 2
def protected2:R2:=(2:ℂ) • P3 2+(3:ℂ) • P4 2
theorem rank_two_exact_H:
 H heavy2=(10:ℂ) • heavy2 ∧ H protected2=0:=by
 unfold heavy2 protected2
 simp only [H_sub,H_add,H_smul,H_P3 (by decide : 0 < (2:ℕ)),H_P4 (by decide : 0 < (2:ℕ)),rank_two_relations.2]
 constructor <;>norm_num <;>module
def probe2(i:Fin 2)(a:Fin 3):Mat 2 ℂ:=
 ![![!![1,0;0,-1],0,!![1,0;0,-1]],![!![1,0;0,-1],!![0,1;1,0],0]] i a
lemma probe2_trace(i:Fin 2)(a:Fin 3):trace (probe2 i a)=0:=by
 fin_cases i<;>fin_cases a<;>norm_num [probe2,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
lemma probe2_P3(i:Fin 2):evMap (probe2 i) (P3 2)=if i=0 then 4 else -4:=by
 rw [P3,DA,DB,map_sub,ev_t22 _ (probe2_trace i),ev_t22 _ (probe2_trace i)]
 fin_cases i<;>norm_num [probe2,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
lemma probe2_P4(i:Fin 2):evMap (probe2 i) (P4 2)=if i=0 then 0 else 4:=by
 rw [P4,DB,DC,map_sub,ev_t22 _ (probe2_trace i),ev_t22 _ (probe2_trace i)]
 fin_cases i<;>norm_num [probe2,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
theorem rank_two_nonzero:heavy2≠0∧protected2≠0:=by
 have M(c:ℂ)(P:R2):evMap (probe2 0) (c • P)=c*evMap (probe2 0) P:=MvPolynomial.smul_eval _ _ _
 have E:evMap (probe2 0) heavy2=4:=by rw [heavy2,map_sub,probe2_P3,probe2_P4];norm_num
 have F:evMap (probe2 0) protected2=8:=by rw [protected2,map_add,M,M,probe2_P3,probe2_P4];norm_num
 constructor<;>intro H
 · rw [H,map_zero] at E;norm_num at E
 · rw [H,map_zero] at F;norm_num at F
theorem redundant_rank_two(x:ℂ):
 Matrix.det (x • (1:Matrix (Fin 4) (Fin 4) ℂ)-mix 2)=x*(x-10)*((x-3)^2+1):=by
 rw [primary_matrix_det _ _ (by norm_num)]
 ring
#print axioms rank_two_relations
#print axioms rank_two_exact_H
#print axioms rank_two_nonzero
#print axioms redundant_rank_two
end AdS5CFT4.SUSY.SL2Finite
