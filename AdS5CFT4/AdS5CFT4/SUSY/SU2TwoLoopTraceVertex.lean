import AdS5CFT4.SUSY.SU2TwoLoopTraceDeriv
/-! Actual BKS three-derivative vertex on a four-letter SU(N)
trace. Color contractions take place before combining derivative
labels. The three gaps can be a spectator matrix or the identity;
identity traces are actual N and traceless single letters vanish. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def U3{K N:ℕ}(φ Z B:Fin K)(F:Poly K N):Poly K N:=
 ∑p:Ix N,∑q:Ix N,∑r:Ix N,
   core (br (S φ) (S Z)) (S B) p q r*d3 φ Z B p q r F
abbrev colCore{K N:ℕ}(φ Z B:Fin K)(p q r:Ix N):Poly K N:=
 core (br (S φ) (S Z)) (S B) p q r
def readF{K N:ℕ}(φ Z B:Fin K)(X Y W:Mat N (Poly K N)):Poly K N:=
 singleRead (br (S φ) (S Z)) (S B) X Y W
lemma sew_t1{K N:ℕ}(φ Z B a:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*t1 a p q r)=
 readF φ Z B (S a) 1 1:=by
 simpa only [t1,readF,Matrix.mul_one] using projected_read (ic K N) (br (S φ) (S Z)) (S B) (S a) 1 1
lemma sew_t2{K N:ℕ}(φ Z B a:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*t2 a p q r)=
 readF φ Z B 1 (S a) 1:=by
 simpa only [t2,readF,Matrix.mul_one] using projected_read (ic K N) (br (S φ) (S Z)) (S B) 1 (S a) 1
lemma sew_t3{K N:ℕ}(φ Z B a:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*t3 a p q r)=
 readF φ Z B 1 1 (S a):=by
 simpa only [t3,readF,Matrix.mul_one] using projected_read (ic K N) (br (S φ) (S Z)) (S B) 1 1 (S a)
lemma sew_r1{K N:ℕ}(φ Z B a:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*t1 a p r q)=
 -readF φ Z B 1 (S a) 1:=by
 simpa only [t1,readF,Matrix.mul_one] using projected_reverse (ic K N) (br (S φ) (S Z)) (S B) (S a) 1 1
lemma sew_r2{K N:ℕ}(φ Z B a:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*t2 a p r q)=
 -readF φ Z B 1 1 (S a):=by
 simpa only [t2,readF,Matrix.mul_one] using projected_reverse (ic K N) (br (S φ) (S Z)) (S B) 1 (S a) 1
lemma sew_r3{K N:ℕ}(φ Z B a:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*t3 a p r q)=
 -readF φ Z B (S a) 1 1:=by
 simpa only [t3,readF,Matrix.mul_one] using projected_reverse (ic K N) (br (S φ) (S Z)) (S B) 1 1 (S a)
def readCut{K N:ℕ}(φ Z B i j k:Fin K):Poly K N:=
 δ Z i • (δ B j • readF φ Z B 1 1 (S k)+δ B k • readF φ Z B 1 (S j) 1)+
 δ Z j • (δ B i • (-readF φ Z B (S k) 1 1)+δ B k • readF φ Z B (S i) 1 1)+
 δ Z k • (δ B i • (-readF φ Z B 1 1 (S j))+δ B j • (-readF φ Z B 1 (S i) 1))
lemma sew_cut{K N:ℕ}(φ Z B i j k:Fin K):
 (∑p:Ix N,∑q:Ix N,∑r:Ix N,colCore φ Z B p q r*dCut Z B p q r i j k)=
 readCut φ Z B i j k:=by
 simp only [dCut,mul_add,mul_smul_comm,smul_add,Finset.sum_add_distrib,←Finset.smul_sum,
   sew_t1,sew_t2,sew_t3,sew_r1,sew_r2,sew_r3,readCut]
theorem actual_U3_T4{K:ℕ}(N:ℕ)(φ Z B i j k l:Fin K):
 U3 φ Z B (T4 N i j k l)=
 δ φ i • readCut φ Z B j k l+δ φ j • readCut φ Z B k l i+
 δ φ k • readCut φ Z B l i j+δ φ l • readCut φ Z B i j k:=by
 simp only [U3,actual_d3,mul_add,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum]
 change δ φ i • _+δ φ j • _+δ φ k • _+δ φ l • _=_
 simp only [sew_cut]
#print axioms actual_U3_T4
end AdS5CFT4.SUSY.SU2TwoLoop
