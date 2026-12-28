import AdS5CFT4.SUSY.SU2TwoLoopDoubleDeriv
import AdS5CFT4.SUSY.SU2TwoLoopDoubleSew
import AdS5CFT4.SUSY.SU2TwoLoopTraceVertex
/-! Actual 2+1 triple derivative on two quadratic traces:
the same trace p,q contribution vanishes and the other
two assignments read opposite orientations of the real
join coefficient. No independent trace-label assumption. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def Kjoin{K N:ℕ}(φ Z B a:Fin K):Poly K N:=
 (N:Poly K N)*trace (S a*br (S B) (br (S φ) (S Z)))
lemma pq_read{K N:ℕ}(φ Z B a:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*
   (trace (PE (ic K N) p*PE (ic K N) q)*cut1 r a))=0:=by
 exact pq_zero (ic K N) _ _ _
lemma pr_read{K N:ℕ}(φ Z B a:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*
   (trace (PE (ic K N) p*PE (ic K N) r)*cut1 q a))=Kjoin φ Z B a:=by
 exact pr_join (ic K N) _ _ _
lemma qr_read{K N:ℕ}(φ Z B a:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*
   (trace (PE (ic K N) q*PE (ic K N) r)*cut1 p a))= -Kjoin φ Z B a:=by
 rw [Finset.sum_comm]
 have H(q p r:Ix N):colCore φ Z B p q r*(trace (PE (ic K N) q*PE (ic K N) r)*cut1 p a)=
     -(colCore φ Z B q p r*(trace (PE (ic K N) q*PE (ic K N) r)*cut1 p a)):=by
   change _=-(core (R:=Poly K N) (br (S φ) (S Z)) (S B) q p r*_)
   rw [core_swap];ring
 simp_rw [H,Finset.sum_neg_distrib,pr_read]
def join3Cut{K N:ℕ}(φ Z B i j k l:Fin K):Poly K N:=
 (δ φ i*δ B j+δ φ j*δ B i) • (δ Z k • Kjoin φ Z B l+δ Z l • Kjoin φ Z B k)-
 (δ Z i*δ B j+δ Z j*δ B i) • (δ φ k • Kjoin φ Z B l+δ φ l • Kjoin φ Z B k)
lemma read_pq{K N:ℕ}(φ Z B i j k l:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*(dt2t2 φ Z p q i j*dt2 B r k l))=0:=by
 simp only [dt2t2,dt2,mul_add,smul_mul_assoc,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum,pq_read,smul_zero,add_zero]
lemma read_pr{K N:ℕ}(φ Z B i j k l:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*(dt2t2 φ B p r i j*dt2 Z q k l))=
 (δ φ i*δ B j+δ φ j*δ B i) • (δ Z k • Kjoin φ Z B l+δ Z l • Kjoin φ Z B k):=by
 simp only [dt2t2,dt2,mul_add,smul_add,smul_mul_assoc,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum,pr_read]
 module
lemma read_qr{K N:ℕ}(φ Z B i j k l:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*(dt2t2 Z B q r i j*dt2 φ p k l))=
 -((δ Z i*δ B j+δ Z j*δ B i) • (δ φ k • Kjoin φ Z B l+δ φ l • Kjoin φ Z B k)):=by
 simp only [dt2t2,dt2,mul_add,smul_add,smul_mul_assoc,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum,qr_read]
 module
theorem actual_U3_T22{K:ℕ}(N:ℕ)(φ Z B i j k l:Fin K):
 U3 φ Z B (T22 N i j k l)=join3Cut φ Z B i j k l+join3Cut φ Z B k l i j:=by
 simp only [U3,third_double,mul_add,Finset.sum_add_distrib,read_pq,read_pr,read_qr,join3Cut,sub_eq_add_neg,zero_add,add_assoc]
#print axioms actual_U3_T22
end AdS5CFT4.SUSY.SU2TwoLoop
