import AdS5CFT4.SUSY.BMNCohomologyLeibniz
/-! The literal seven-letter t^24 SU(2) threshold representative O0′
of arXiv:2304.10155 Eq.3.15, in its paper's Q convention Eq.3.14.
Prove closure by actual Grassmann signs and cyclic cancellation.
Nonexactness of this threshold candidate is a separate question;
the Cartan graviton witness does not establish it. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology

def svec(m n:I):Odd:=∑c:I,phi m c • basis (n,c)
def S(m n:I):E:=ExteriorAlgebra.ι R (svec m n)
def D(n:I):E:=S n n-S (n+1) (n+1)
lemma S_true(m n:I):S m n=∑c:I,phi m c • psi n c:=by
 simp [S,svec,psi]
lemma S_grade(m n:I):parityE (S m n)= -S m n:=parity_ι _
lemma D_grade(n:I):parityE (D n)= -D n:=by simp [D,map_sub,S_grade,sub_eq_add_neg,add_comm]
lemma S_anti(m n p q:I):S m n*S p q= -(S p q*S m n):=
 eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
lemma D_vec(n:I):D n=ExteriorAlgebra.ι R (svec n n-svec (n+1) (n+1)):=by
 simp [D,S,map_sub]
lemma D_sq(n:I):D n*D n=0:=by rw [D_vec,ExteriorAlgebra.ι_sq_zero]
lemma D_anti(n m p:I):D n*S m p= -(S m p*D n):=by
 rw [D_vec,S]
 exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
lemma K_S(m n:I):Koszul (S m n)=algebraMap R E (∑c:I,phi m c*qval n c):=by
 rw [S_true,map_sum]
 simp_rw [map_smul,Koszul_psi,Algebra.smul_def,←map_mul]
 rw [map_sum]
lemma K_off(m n:I)(h:m≠n):Koszul (S m n)=0:=by
 rw [K_S]
 suffices H:(∑c:I,phi m c*qval n c)=0 by rw [H,map_zero]
 fin_cases m <;>fin_cases n <;>simp at h
 all_goals norm_num [qval,cross,eps,Fin.sum_univ_three] <;>ring
lemma K_diag(n:I):Koszul (S n n)=Koszul (S (n+1) (n+1)):=by
 rw [K_S,K_S]
 apply congrArg (algebraMap R E)
 fin_cases n <;>norm_num [qval,cross,eps,Fin.sum_univ_three] <;>ring
lemma K_D(n:I):Koszul (D n)=0:=by rw [D,map_sub,K_diag,sub_self]
lemma psi_anti(m n a b:I):psi m a*psi n b= -(psi n b*psi m a):=
 eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
lemma psi_sq(m c:I):psi m c*psi m c=0:=ExteriorAlgebra.ι_sq_zero _
lemma qTriple(m n p a b c:I):
 Koszul (psi m a*psi n b*psi p c)=
 qval m a • (psi n b*psi p c)-qval n b • (psi m a*psi p c)+qval p c • (psi m a*psi n b):=by
 rw [mul_assoc,Koszul_odd_product,Koszul_odd_product,Koszul_psi,mul_sub,mul_smul_comm,
   ←mul_assoc,←Algebra.commutes (qval p c) (psi m a*psi n b),←Algebra.smul_def]
 abel
def T(m n:I):E:=∑a:I,∑b:I,∑c:I,(eps a b c:R) • (psi m a*psi n b*psi n c)
lemma S_mul(m n p q:I):S m n*S p q=
 ∑a:I,∑b:I,(phi m a*phi p b) • (psi n a*psi q b):=by
 rw [S_true,S_true,Finset.sum_mul]
 simp_rw [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
lemma KT_cycle(n:I):Koszul (T (n+1) n)=
 -(2:R) • (D n*S (n+2) n+S (n+2) (n+1)*S (n+1) n):=by
 rw [D,sub_mul,S_mul,S_mul,S_mul]
 unfold T
 simp_rw [map_sum,map_smul,qTriple]
 simp only [Fin.sum_univ_three,eps]
 -- reorder each actual same-flavor pair to ascending color coordinates
 simp only [psi_anti n n 1 0,psi_anti n n 2 0,psi_anti n n 2 1,psi_sq]
 fin_cases n <;>norm_num [qval,cross,eps,Fin.sum_univ_three,smul_add,smul_sub,smul_smul,smul_neg] <;>module

def term(n:I):E:=D n*S n (n+2)*T (n+1) n
def tri(n:I):E:=S n (n+2)*S (n+2) (n+1)*S (n+1) n
def O0prime:E:=∑n:I,term n
lemma D_S_D(n:I):D n*S n (n+2)*D n=0:=by
 rw [D_anti,neg_mul,mul_assoc,D_sq,mul_zero,neg_zero]
lemma K_term(n:I):Koszul (term n)= -(2:R) • (D n*tri n):=by
 have H:n≠n+2:=by fin_cases n <;> decide
 have C:Koszul (D n*S n (n+2))=0:=by
  rw [Koszul_mul,K_D,K_off n (n+2) H,zero_mul,mul_zero,add_zero]
 unfold term tri
 rw [Koszul_mul,C,zero_mul,zero_add,map_mul,D_grade,S_grade,neg_mul_neg,KT_cycle,mul_smul_comm,
    mul_add,←mul_assoc,D_S_D,zero_mul,zero_add]
 -- only ordinary associativity is used after the odd squares vanish
 congr 1
 noncomm_ring
lemma S_cycle(a b c d e f:I):S a b*S c d*S e f=S c d*S e f*S a b:=by
 rw [S_anti a b c d,neg_mul,mul_assoc,S_anti a b e f,mul_neg,neg_neg,mul_assoc]
lemma tri_same(n:I):tri n=tri 0:=by
 fin_cases n
 · rfl
 · change S 1 0*S 0 2*S 2 1=S 0 2*S 2 1*S 1 0
   exact S_cycle 1 0 0 2 2 1
 · change S 2 1*S 1 0*S 0 2=S 0 2*S 2 1*S 1 0
   exact (S_cycle 2 1 1 0 0 2).trans (S_cycle 1 0 0 2 2 1)
lemma D_total:∑n:I,D n=0:=by
 simp only [Fin.sum_univ_three,D]
 change S 0 0-S 1 1+(S 1 1-S 2 2)+(S 2 2-S 0 0)=0
 abel
theorem threshold_closed:Koszul O0prime=0:=by
 unfold O0prime
 simp_rw [map_sum,K_term,tri_same,←Finset.smul_sum,←Finset.sum_mul,D_total,zero_mul,smul_zero]
def threshold:A:=Finsupp.single 0 O0prime
theorem full_threshold_closed:Q threshold=0:=by
 rw [threshold,Q_single,threshold_closed]
 simp
#print axioms KT_cycle
#print axioms threshold_closed
#print axioms full_threshold_closed
end AdS5CFT4.SUSY.BMNCohomology
