import AdS5CFT4.Protected.BKSTotalGaussDerivative
import AdS5CFT4.Protected.BKSActualDerivativeRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.MultiFlavorJM (scalarPairLow)
open scoped Classical BigOperators
variable {N:ℕ}
lemma totalGauss_neg(u v:Fin N)(F:Poly 2 N):totalGauss u v (-F)= -totalGauss u v F:=by simpa only [zero_sub,totalGauss_zero] using totalGauss_sub u v 0 F
lemma actual_gauss_second(a b:Fin 2)(u v i j k:Fin N)(F:Poly 2 N)(h:totalGauss u v F=0):
 totalGauss u v (pderiv (b,(k,j)) (pderiv (a,(i,k)) F))=
 (if j=u then pderiv (b,(k,v)) (pderiv (a,(i,k)) F) else 0)-(if k=v then pderiv (b,(u,j)) (pderiv (a,(i,k)) F) else 0)+
 (if k=u then pderiv (b,(k,j)) (pderiv (a,(i,v)) F) else 0)-(if i=v then pderiv (b,(k,j)) (pderiv (a,(u,k)) F) else 0):=by
 rw [actual_totalGauss_diff,actual_totalGauss_diff,h]
 simp only [map_zero,zero_add,map_sub]
 split_ifs <;> (try simp only [map_zero]) <;>ring
def orderedLowRead(a b:Fin 2)(i j:Fin N)(F:Poly 2 N):Poly 2 N:=∑k:Fin N,pderiv (b,(k,j)) (pderiv (a,(i,k)) F)
lemma actual_gauss_orderedLow(a b:Fin 2)(u v i j:Fin N)(F:Poly 2 N)(h:totalGauss u v F=0):
 totalGauss u v (orderedLowRead a b i j F)=
 (if j=u then orderedLowRead a b i v F else 0)-(if i=v then orderedLowRead a b u j F else 0):=by
 unfold orderedLowRead
 rw [totalGauss_sum]
 have E(k:Fin N):=actual_gauss_second a b u v i j k F h
 simp_rw [E]
 simp only [sum_add_distrib,sum_sub_distrib]
 have A:(∑k:Fin N,if j=u then pderiv (b,(k,v)) (pderiv (a,(i,k)) F) else 0)=(if j=u then ∑k:Fin N,pderiv (b,(k,v)) (pderiv (a,(i,k)) F) else 0):=by by_cases H:j=u <;>simp [H]
 have B:(∑k:Fin N,if k=v then pderiv (b,(u,j)) (pderiv (a,(i,k)) F) else 0)=pderiv (b,(u,j)) (pderiv (a,(i,v)) F):=by simp
 have C0:(∑k:Fin N,if k=u then pderiv (b,(k,j)) (pderiv (a,(i,v)) F) else 0)=pderiv (b,(u,j)) (pderiv (a,(i,v)) F):=by simp
 have D:(∑k:Fin N,if i=v then pderiv (b,(k,j)) (pderiv (a,(u,k)) F) else 0)=(if i=v then ∑k:Fin N,pderiv (b,(k,j)) (pderiv (a,(u,k)) F) else 0):=by by_cases H:i=v <;>simp [H]
 rw [A,B,C0,D];ring
lemma pairLow_ordered(a b:Fin 2)(i j:Fin N)(F:Poly 2 N):scalarPairLow a b (i,j) F=orderedLowRead a b i j F-orderedLowRead b a i j F:=by simp only [scalarPairLow,orderedLowRead,sum_sub_distrib]
lemma actual_gauss_pairLow(a b:Fin 2)(u v i j:Fin N)(F:Poly 2 N)(h:totalGauss u v F=0):
 totalGauss u v (scalarPairLow a b (i,j) F)=
 (if j=u then scalarPairLow a b (i,v) F else 0)-(if i=v then scalarPairLow a b (u,j) F else 0):=by
 simp only [pairLow_ordered,totalGauss_sub,actual_gauss_orderedLow _ _ _ _ _ _ F h]
 split_ifs <;>ring
lemma bks_low_entry(a b:Fin 2)(i j:Fin N)(F:Poly 2 N):(bksLowRead a b F) i j= -scalarPairLow a b (j,i) F:=by rw [actual_bks_lowRead];rfl
theorem actual_totalGauss_low_entry(a b:Fin 2)(u v i j:Fin N)(F:Poly 2 N)(h:totalGauss u v F=0):
 totalGauss u v ((bksLowRead a b F) i j)=
 (if i=u then (bksLowRead a b F) v j else 0)-(if j=v then (bksLowRead a b F) i u else 0):=by
 simp only [bks_low_entry,totalGauss_neg,actual_gauss_pairLow _ _ _ _ _ _ F h]
 split_ifs <;>ring
lemma actual_bksLow_traceZero(a b:Fin 2)(F:Poly 2 N):trace (bksLowRead a b F)=0:=by
 change (∑i:Fin N,(bksLowRead a b F) i i)=0
 simp_rw [bks_low_entry,Finset.sum_neg_distrib]
 simp only [scalarPairLow,sum_sub_distrib]
 have T:(∑i:Fin N,∑k:Fin N,pderiv (a,(k,i)) (pderiv (b,(i,k)) F))=∑i:Fin N,∑k:Fin N,pderiv (b,(k,i)) (pderiv (a,(i,k)) F):=by
   rw [sum_comm]
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro k _;rw [pderiv_comm]
 rw [T,sub_self,neg_zero]
#print axioms actual_totalGauss_low_entry
#print axioms actual_bksLow_traceZero
end AdS5CFT4.Protected.TwoLoopBPS
