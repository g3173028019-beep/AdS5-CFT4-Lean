import AdS5CFT4.Protected.BKSInvariantLowRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
def invComm(N:ℕ):Mat N (Poly 2 N):=br (S (N:=N) (0:Fin 2)) (S 1)
lemma inv_unit_br_entry{R:Type*}[CommRing R](A:Mat N R)(u v i j:Fin N):br (E (u,v)) A i j=(if u=i then A v j else 0)-(if v=j then A i u else 0):=by
 rw [br,Matrix.sub_apply]
 have L:((E (u,v):Mat N R)*A) i j=if u=i then A v j else 0:=by
   unfold E
   by_cases h:u=i
   · subst i;rw [Matrix.single_mul_apply_same];simp
   · simp [Matrix.mul_apply,Matrix.single_apply,h,Ne.symm h]
 have R:(A*(E (u,v):Mat N R)) i j=if v=j then A i u else 0:=by
   unfold E
   by_cases h:v=j
   · subst j;rw [Matrix.mul_single_apply_same];simp
   · simp [Matrix.mul_apply,Matrix.single_apply,h,Ne.symm h]
 rw [L,R]
lemma inv_comm_dmX(p:Ix N):dm (0:Fin 2) p (invComm N)=br (E p) (S 1):=by
 unfold invComm
 rw [bks_br_center,bks_br_center_right]
 unfold br
 rw [dm_sub,dm_mul,dm_mul,dm_Z,dm_Z]
 norm_num [zero_mul,mul_zero,zero_add,add_zero]
lemma inv_comm_dmY(p:Ix N):dm (1:Fin 2) p (invComm N)= -br (E p) (S 0):=by
 unfold invComm
 rw [bks_br_center,bks_br_center_right]
 unfold br
 rw [dm_sub,dm_mul,dm_mul,dm_Z,dm_Z]
 norm_num [zero_mul,mul_zero,zero_add,add_zero] <;> abel
lemma inv_comm_dX(p:Ix N)(i j:Fin N):pderiv (0,p) (invComm N i j)=br (E p) (S 1) i j:=congrArg (fun M:Mat N (Poly 2 N)=>M i j) (inv_comm_dmX p)
lemma inv_comm_dY(p:Ix N)(i j:Fin N):pderiv (1,p) (invComm N i j)= -(br (E p) (S 0) i j):=congrArg (fun M:Mat N (Poly 2 N)=>M i j) (inv_comm_dmY p)
lemma inv_unit_divergence{R:Type*}[CommRing R](A:Mat N R)(h:trace A=0)(i j:Fin N):
 (∑k:Fin N,(br (E (j,k)) A i k-br (E (k,i)) A k j))= -2*(N:R)*A i j:=by
 have T(k:Fin N):br (E (j,k)) A i k-br (E (k,i)) A k j=(if i=j then 2*A k k else 0)-2*A i j:=by
   rw [inv_unit_br_entry,inv_unit_br_entry]
   by_cases e:i=j
   · subst j;simp <;>ring
   · simp [e,Ne.symm e] <;>ring
 simp_rw [T,sum_sub_distrib]
 have M:(∑k:Fin N,if i=j then 2*A k k else 0)=0:=by
   by_cases e:i=j
   · simp only [e,if_true,←mul_sum]
     change 2*trace A=0
     rw [h,mul_zero]
   · simp [e]
 rw [M]
 simp [nsmul_eq_mul] <;>ring
lemma actual_inv_comm_divX(hN:0<N)(i j:Fin N):
 (∑k:Fin N,(pderiv (0,(j,k)) (invComm N i k)-pderiv (0,(k,i)) (invComm N k j)))= -2*(N:Poly 2 N)*S (N:=N) (1:Fin 2) i j:=by
 simp only [inv_comm_dX]
 exact inv_unit_divergence _ (S_trace hN 1) i j
lemma actual_inv_comm_divY(hN:0<N)(i j:Fin N):
 (∑k:Fin N,(pderiv (1,(j,k)) (invComm N i k)-pderiv (1,(k,i)) (invComm N k j)))= 2*(N:Poly 2 N)*S (N:=N) (0:Fin 2) i j:=by
 simp only [inv_comm_dY]
 calc
  _= -(∑k:Fin N,(br (E (j,k)) (S (N:=N) (0:Fin 2)) i k-br (E (k,i)) (S 0) k j)):=by rw [←sum_neg_distrib];apply sum_congr rfl;intro k _;ring
  _=_:=by rw [inv_unit_divergence _ (S_trace hN 0)];ring
#print axioms inv_comm_dX
#print axioms inv_comm_dY
#print axioms actual_inv_comm_divX
#print axioms actual_inv_comm_divY
end AdS5CFT4.Protected.TwoLoopBPS
