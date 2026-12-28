import AdS5CFT4.Protected.BKSLongSGradient
import AdS5CFT4.Protected.L5BKSMeasuredSourcePair
import AdS5CFT4.Protected.BKSCommWitnessPhysical
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
lemma ncL_Ycomm{R:Type*}[CommRing R](X:Mat N R)(h:trace X=0): (∑p:Ix N,trace (br X (E p)*br X (E (d p))))= -2*(N:R)*trace (X*X):=by
 have T(p:Ix N):trace (br X (E p)*br X (E (d p)))=trace (X*E p*X*E (d p)*1)-trace (X*E p*1*E (d p)*X)-trace (1*E p*(X*X)*E (d p)*1)+trace (1*E p*X*E (d p)*X):=by
   simp only [br,mul_sub,sub_mul,Matrix.trace_sub,Matrix.mul_assoc,Matrix.one_mul,Matrix.mul_one];ring
 simp_rw [T]
 simp only [sum_add_distrib,sum_sub_distrib]
 rw [sewRev X X (1:Mat N R),sewRev X (1:Mat N R) X,sewRev (1:Mat N R) (X*X) (1:Mat N R),sewRev (1:Mat N R) X X]
 simp only [Matrix.trace_one,Fintype.card_fin,h,zero_mul,mul_zero,zero_sub,sub_zero,add_zero,Matrix.one_mul,Matrix.mul_one];ring
lemma ncK_Ymark(p:Ix N):pderiv (1,p) (ncK N)=2*trace (br (S (N:=N) (0:Fin 2)) (E p)*ncC N):=by
 rw [ncK,dm_trace,dm_mul,ncC_dm_centerY,Matrix.trace_add,Matrix.trace_mul_comm (ncC N) (br (S 0) (E p))];ring
lemma ncK_Ysecond(p r:Ix N):pderiv (1,r) (pderiv (1,p) (ncK N))=2*trace (br (S (N:=N) (0:Fin 2)) (E p)*br (S 0) (E r)):=by
 rw [ncK_Ymark,show (2:Poly 2 N)*trace (br (S (N:=N) (0:Fin 2)) (E p)*ncC N)=C (2:ℂ)*trace (br (S 0) (E p)*ncC N) by rw [map_ofNat],pderiv_C_mul,dm_trace,dm_mul,bks_dm_br,l5_dm_X,dm_E,ncC_dm_centerY]
 simp [br,map_ofNat]
theorem actual_ncK_Ylap(hN:0<N):l5YLap (ncK N)= -4*(N:Poly 2 N)*ncA N:=by
 unfold l5YLap
 simp_rw [ncK_Ysecond,←Finset.mul_sum,ncL_Ycomm _ (S_trace hN 0)]
 simp only [ncA,invCoord,Matrix.cons_val_zero];ring
lemma ncA_Yoff(hN:0<N)(p:Ix N):pderiv (1,p) (ncA N)=0:=by
 have T:=congrArg (fun M:Mat N (Poly 2 N)=>M p.2 p.1) (ncGrad_AY (N:=N) hN)
 simpa only [ncGrad,Matrix.zero_apply,Prod.mk.eta] using T
lemma ncYlap_factor(F G:Poly 2 N)(h:∀p:Ix N,pderiv (1,p) F=0):l5YLap (F*G)=F*l5YLap G:=by
 unfold l5YLap
 have T(p:Ix N):pderiv (1,d p) (pderiv (1,p) (F*G))=F*pderiv (1,d p) (pderiv (1,p) G):=by rw [pderiv_mul,h p,zero_mul,zero_add,pderiv_mul,h (d p),zero_mul,zero_add]
 simp_rw [T,←Finset.mul_sum]
theorem actual_ncU_Ylap(hN:0<N):l5YLap (ncA N*ncK N)= -4*(N:Poly 2 N)*(ncA N)^2:=by rw [ncYlap_factor _ _ (ncA_Yoff hN),actual_ncK_Ylap hN];ring
lemma ncSource_factor(N:ℕ):ncSource N=(ncA N)^2*l5Light N:=by
 rw [actual_ncSource_read]
 simp only [ncA,invCoord,Matrix.cons_val_zero,l5Light,pureTrace,pow_two]
theorem actual_ncSource_Ylap(hN:0<N):l5YLap (ncSource N)=2*((N:Poly 2 N)^2-1)*(ncA N)^2:=by
 rw [ncSource_factor,ncYlap_factor _ _ (fun p=>by rw [pow_two,pderiv_mul,ncA_Yoff hN p,zero_mul,mul_zero,zero_add]),actual_l5_light_Ylap hN];ring
#print axioms actual_ncK_Ylap
#print axioms actual_ncU_Ylap
#print axioms actual_ncSource_Ylap
end AdS5CFT4.Protected.TwoLoopBPS
