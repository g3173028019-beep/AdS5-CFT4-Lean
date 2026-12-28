import AdS5CFT4.Protected.L5BKSTwoLoopEigen
import AdS5CFT4.Protected.TwoLoopBPSProjectedColor
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
def l5Heavy(N:ℕ):Poly 2 N:=pureTrace N 0 3
def l5Light(N:ℕ):Poly 2 N:=pureTrace N 1 2
def l5YLap(F:Poly 2 N):Poly 2 N:=∑p:Ix N,pderiv (1,d p) (pderiv (1,p) F)
lemma bks_dm_add(a:Fin 2)(p:Ix N)(A B:Mat N (Poly 2 N)):dm a p (A+B)=dm a p A+dm a p B:=by apply Matrix.ext;intro i j;simp [dm]
lemma bks_dm_br(a:Fin 2)(p:Ix N)(A B:Mat N (Poly 2 N)):dm a p (br A B)=br (dm a p A) B+br A (dm a p B):=by unfold br;rw [dm_sub,dm_mul,dm_mul];abel
lemma l5_dm_X(p:Ix N):dm (1:Fin 2) p (S (N:=N) 0)=0:=by rw [dm_S];norm_num [δ]
lemma l5_dm_comm(p:Ix N):dm (1:Fin 2) p (br (S (N:=N) 0) (S 1))=br (S 0) (PE (ic 2 N) p):=by rw [bks_dm_br,l5_dm_X,dm_S];simp [δ,br]
lemma l5_dm_mark_comm(p r:Ix N):dm (1:Fin 2) r (br (S (N:=N) 0) (PE (ic 2 N) p))=0:=by rw [bks_dm_br,l5_dm_X,dm_PE];simp [br]
lemma l5_long_first(p:Ix N):pderiv (1,p) (length5Long N)=
 trace (S (N:=N) 0*br (S 0) (PE (ic 2 N) p)*br (S 0) (S 1)+S 0*br (S 0) (S 1)*br (S 0) (PE (ic 2 N) p)):=by
 unfold length5Long
 rw [dm_trace,dm_mul,dm_mul,l5_dm_X,l5_dm_comm,zero_mul,zero_add]
lemma l5_long_second(p r:Ix N):pderiv (1,r) (pderiv (1,p) (length5Long N))=
 trace (S (N:=N) 0*br (S 0) (PE (ic 2 N) p)*br (S 0) (PE (ic 2 N) r))+
 trace (S 0*br (S 0) (PE (ic 2 N) r)*br (S 0) (PE (ic 2 N) p)):=by
 rw [l5_long_first,dm_trace,bks_dm_add]
 simp only [dm_mul,l5_dm_X,l5_dm_mark_comm,l5_dm_comm,zero_mul,mul_zero,zero_add,add_zero,Matrix.trace_add]
lemma br_drop_PE{R:Type*}[CommRing R](A:Mat N R)(α:R)(p:Ix N):br A (PE α p)=br A (E p):=by
 unfold PE br;rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul];abel
lemma lap_comm_trace{R:Type*}[CommRing R](A:Mat N R)(h:trace A=0):
 (∑p:Ix N,trace (A*br A (E p)*br A (E (d p))))= -(N:R)*trace (A^3):=by
 have T(p:Ix N):trace (A*br A (E p)*br A (E (d p)))=
 trace ((A*A)*E p*A*E (d p)*1)-trace ((A*A)*E p*1*E (d p)*A)-trace (A*E p*(A*A)*E (d p)*1)+trace (A*E p*A*E (d p)*A):=by
   simp only [br,mul_sub,sub_mul,Matrix.trace_sub,Matrix.mul_assoc,Matrix.one_mul,Matrix.mul_one];ring
 simp_rw [T]
 simp only [sum_add_distrib,sum_sub_distrib,sewRev,Matrix.trace_one,Fintype.card_fin,h,zero_mul,mul_zero,zero_sub,sub_zero,add_zero,Matrix.one_mul]
 rw [pow_succ,pow_two];simp only [Matrix.mul_assoc];ring
lemma lap_comm_trace_swap{R:Type*}[CommRing R](A:Mat N R)(h:trace A=0):
 (∑p:Ix N,trace (A*br A (E (d p))*br A (E p)))= -(N:R)*trace (A^3):=by
 let D:Ix N≃Ix N:=Equiv.prodComm (Fin N) (Fin N)
 have T:=D.sum_comp (fun p:Ix N=>trace (A*br A (E p)*br A (E (d p))))
 simpa [D,d,Prod.swap] using T.trans (lap_comm_trace A h)
theorem actual_l5_long_Ylap(hN:0<N):l5YLap (length5Long N)= -2*(N:Poly 2 N)*l5Heavy N:=by
 unfold l5YLap
 simp_rw [l5_long_second,br_drop_PE,sum_add_distrib,lap_comm_trace _ (S_trace hN 0),lap_comm_trace_swap _ (S_trace hN 0)]
 unfold l5Heavy pureTrace;ring
#print axioms actual_l5_long_Ylap
end AdS5CFT4.Protected.TwoLoopBPS
