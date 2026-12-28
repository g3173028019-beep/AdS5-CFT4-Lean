import AdS5CFT4.Protected.BKSInvariantCommDivergence
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
def invQ(N:ℕ)(F:InvPoly):Poly 2 N:=invPull N (invLap F)
def invQd(N:ℕ)(F:InvPoly)(r:Fin 3):Poly 2 N:=invPull N (pderiv r (invLap F))
def invCubic(N:ℕ)(c:Fin 2):Mat N (Poly 2 N):=br (invComm N) (S c)
lemma invQ_cutX(hN:0<N)(F:InvPoly)(i j:Fin N):pderiv (0,(i,j)) (invQ N F)=2*S (N:=N) (0:Fin 2) j i*invQd N F 0+S (N:=N) (1:Fin 2) j i*invQd N F 1:=actual_inv_dX hN (invLap F) i j
lemma invQ_cutY(hN:0<N)(F:InvPoly)(i j:Fin N):pderiv (1,(i,j)) (invQ N F)=S (N:=N) (0:Fin 2) j i*invQd N F 1+2*S (N:=N) (1:Fin 2) j i*invQd N F 2:=actual_inv_dY hN (invLap F) i j
lemma invQ_low(hN:0<N)(F:InvPoly):bksLowRead 0 1 (invPull N F)=invQ N F • invComm N:=actual_inv_bksLow hN F
lemma inv_direct_Xterm(hN:0<N)(F:InvPoly)(i j k:Fin N):
 pderiv (0,(j,k)) (invQ N F*invComm N i k)-pderiv (0,(k,i)) (invQ N F*invComm N k j)=
 invQ N F*(pderiv (0,(j,k)) (invComm N i k)-pderiv (0,(k,i)) (invComm N k j))+
 (2*invQd N F 0)*(invComm N i k*S 0 k j-S 0 i k*invComm N k j)+invQd N F 1*(invComm N i k*S 1 k j-S 1 i k*invComm N k j):=by
 rw [pderiv_mul,pderiv_mul,invQ_cutX hN,invQ_cutX hN];ring
lemma inv_direct_Yterm(hN:0<N)(F:InvPoly)(i j k:Fin N):
 pderiv (1,(j,k)) (invQ N F*invComm N i k)-pderiv (1,(k,i)) (invQ N F*invComm N k j)=
 invQ N F*(pderiv (1,(j,k)) (invComm N i k)-pderiv (1,(k,i)) (invComm N k j))+
 invQd N F 1*(invComm N i k*S 0 k j-S 0 i k*invComm N k j)+(2*invQd N F 2)*(invComm N i k*S 1 k j-S 1 i k*invComm N k j):=by
 rw [pderiv_mul,pderiv_mul,invQ_cutY hN,invQ_cutY hN];ring
theorem actual_inv_directX(hN:0<N)(F:InvPoly):directMatrix 0 1 0 (invPull N F)=(-2*(N:Poly 2 N)*invQ N F)•S 1+(2*invQd N F 0)•invCubic N 0+invQd N F 1•invCubic N 1:=by
 apply Matrix.ext;intro i j
 rw [actual_directMatrix_entry,invQ_low hN]
 simp only [Matrix.smul_apply,smul_eq_mul,inv_direct_Xterm hN,sum_add_distrib,←mul_sum,actual_inv_comm_divX hN]
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,invCubic,br,Matrix.sub_apply,Matrix.mul_apply,←sum_sub_distrib]
 ring
theorem actual_inv_directY(hN:0<N)(F:InvPoly):directMatrix 0 1 1 (invPull N F)=(2*(N:Poly 2 N)*invQ N F)•S 0+invQd N F 1•invCubic N 0+(2*invQd N F 2)•invCubic N 1:=by
 apply Matrix.ext;intro i j
 rw [actual_directMatrix_entry,invQ_low hN]
 simp only [Matrix.smul_apply,smul_eq_mul,inv_direct_Yterm hN,sum_add_distrib,←mul_sum,actual_inv_comm_divY hN]
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,invCubic,br,Matrix.sub_apply,Matrix.mul_apply,←sum_sub_distrib]
 ring
#print axioms actual_inv_directX
#print axioms actual_inv_directY
end AdS5CFT4.Protected.TwoLoopBPS
