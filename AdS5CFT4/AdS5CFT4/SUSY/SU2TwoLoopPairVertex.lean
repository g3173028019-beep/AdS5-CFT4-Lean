import AdS5CFT4.SUSY.SU2TwoLoopPairColor
import AdS5CFT4.SUSY.SL2FiniteTrace4Deriv
/-! Literal BKS D2 and the original quadratic D4 generator term,
on the very same coordinate polynomials. The pair cuts are exact
at arbitrary finite rank, including identity color-loop factors. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def U2{K N:ℕ}(φ Z:Fin K)(F:Poly K N):Poly K N:=
 ∑p:Ix N,∑q:Ix N,kappa (br (S φ) (S Z)) p q*pderiv (Z,q) (pderiv (φ,p) F)
def D2{K N:ℕ}(φ Z:Fin K)(F:Poly K N):Poly K N:= -2*U2 φ Z F
def Q4{K N:ℕ}(φ Z:Fin K)(F:Poly K N):Poly K N:=
 -2*(∑p:Ix N,∑q:Ix N,
   (∑a:Ix N,trace (br (br (S φ) (S Z)) (E (d a))*br (br (E (d p)) (E (d q))) (E a)))*
     pderiv (Z,q) (pderiv (φ,p) F))
theorem Q4_read{K N:ℕ}(φ Z:Fin K)(F:Poly K N):Q4 φ Z F= -2*(N:Poly K N)*D2 φ Z F:=by
 unfold Q4 D2 U2
 -- Read each coefficient before multiplying the coordinate derivative.
 simp only [Finset.mul_sum,←mul_assoc]
 apply Finset.sum_congr rfl;intro p _
 apply Finset.sum_congr rfl;intro q _
 rw [←Finset.mul_sum,original_quadratic_reduction]
 simp only [mul_assoc]
def pairF{K N:ℕ}(φ Z:Fin K)(X Y:Mat N (Poly K N)):Poly K N:=
 trace (br (S φ) (S Z)*X)*trace Y-trace X*trace (Y*br (S φ) (S Z))
def pairCut{K N:ℕ}(φ Z i j k:Fin K):Poly K N:=
 δ Z i • pairF φ Z 1 (S j*S k)+
 δ Z j • pairF φ Z (S i) (S k)+
 δ Z k • pairF φ Z (S i*S j) 1
lemma pair_cut{K N:ℕ}(φ Z i j k:Fin K):
 (∑p:Ix N,∑q:Ix N,kappa (br (S φ) (S Z)) p q*pderiv (Z,q) (cut3 p i j k))=
 pairCut φ Z i j k:=by
 simp only [d_cut3,mul_add,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum]
 have A(p q:Ix N):trace (PE (ic K N) p*PE (ic K N) q*S j*S k)=
      trace (PE (ic K N) p*1*PE (ic K N) q*(S j*S k)):=by simp [mul_assoc]
 have B(p q:Ix N):trace (PE (ic K N) p*S i*S j*PE (ic K N) q)=
      trace (PE (ic K N) p*(S i*S j)*PE (ic K N) q*1):=by simp [mul_assoc]
 simp_rw [A,B,pair_sew]
 rfl
theorem actual_U2_T4{K:ℕ}(N:ℕ)(φ Z i j k l:Fin K):
 U2 φ Z (T4 N i j k l)=
 δ φ i • pairCut φ Z j k l+δ φ j • pairCut φ Z k l i+
 δ φ k • pairCut φ Z l i j+δ φ l • pairCut φ Z i j k:=by
 simp only [U2,d_T4,map_add,pd_smul,mul_add,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum,pair_cut]
#print axioms Q4_read
#print axioms actual_U2_T4
end AdS5CFT4.SUSY.SU2TwoLoop
