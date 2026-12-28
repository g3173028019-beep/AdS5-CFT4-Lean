import AdS5CFT4.Protected.BKSInvariantTraceCoordinates
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.MultiFlavorJM (scalarPairLow)
open scoped Classical BigOperators
variable {N:ℕ}
def invLap (F:InvPoly):InvPoly:=4*pderiv 0 (pderiv 2 F)-pderiv 1 (pderiv 1 F)
lemma inv_center_deriv (c a:Fin 2)(p:Ix N)(i j:Fin N):pderiv (c,p) (S (N:=N) a i j)=(δ c a • PE (ic 2 N) p :Mat N (Poly 2 N)) i j:=by
 exact congrArg (fun M:Mat N (Poly 2 N)=>M i j) (dm_S c a p)
lemma inv_dS_same (a:Fin 2)(p:Ix N)(i j:Fin N):pderiv (a,p) (S (N:=N) a i j)=PE (ic 2 N) p i j:=by rw [inv_center_deriv];simp [δ]
lemma inv_dS_off (a b:Fin 2)(h:a≠b)(p:Ix N)(i j:Fin N):pderiv (a,p) (S (N:=N) b i j)=0:=by rw [inv_center_deriv];simp [δ,h]
lemma actual_inv_low_term(hN:0<N)(F:InvPoly)(i j k:Fin N):
 pderiv (1,(k,j)) (pderiv (0,(i,k)) (invPull N F))-pderiv (0,(k,j)) (pderiv (1,(i,k)) (invPull N F))=
 (S (N:=N) (0:Fin 2) k i*S 1 j k-S 1 k i*S 0 j k)*invPull N (invLap F):=by
 rw [actual_inv_dX hN F i k,actual_inv_dY hN F i k]
 have n2(e:Fin 2×Ix N):pderiv e (2:Poly 2 N)=0:=(pderiv e).map_natCast 2
 simp only [map_add,pderiv_mul,n2,inv_dS_same,inv_dS_off 0 1 (by decide),inv_dS_off 1 0 (by decide),zero_mul,mul_zero,zero_add,add_zero]
 simp only [actual_inv_dY hN,actual_inv_dX hN]
 simp only [pderiv_comm (2:Fin 3) 0 F,pderiv_comm (2:Fin 3) 1 F,pderiv_comm (1:Fin 3) 0 F,invLap,map_sub,map_mul,map_ofNat]
 ring
theorem actual_inv_scalarLow (hN:0<N)(F:InvPoly)(i j:Fin N):scalarPairLow 0 1 (i,j) (invPull N F)= -(br (S (N:=N) (0:Fin 2)) (S 1) j i)*invPull N (invLap F):=by
 unfold scalarPairLow
 simp only [actual_inv_low_term hN,←sum_mul]
 have T:(∑k:Fin N,(S (N:=N) (0:Fin 2) k i*S 1 j k-S 1 k i*S 0 j k))= -(br (S (N:=N) (0:Fin 2)) (S 1) j i):=by
   simp only [br,Matrix.sub_apply,Matrix.mul_apply,←sum_sub_distrib,←sum_neg_distrib]
   apply sum_congr rfl;intro k _;ring
 rw [T]
theorem actual_inv_bksLow (hN:0<N)(F:InvPoly):bksLowRead 0 1 (invPull N F)=invPull N (invLap F) • br (S (N:=N) (0:Fin 2)) (S 1):=by
 apply Matrix.ext;intro i j
 rw [bks_low_entry]
 simp only [actual_inv_scalarLow hN,Matrix.smul_apply,smul_eq_mul]
 ring
#print axioms actual_inv_scalarLow
#print axioms actual_inv_bksLow
end AdS5CFT4.Protected.TwoLoopBPS
