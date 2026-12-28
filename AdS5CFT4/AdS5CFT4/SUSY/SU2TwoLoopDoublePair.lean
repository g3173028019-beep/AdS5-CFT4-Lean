import AdS5CFT4.SUSY.SU2TwoLoopPairVertex
import AdS5CFT4.SUSY.SL2FiniteDoubleDeriv
/-! The pair derivative on two length-two traces: same-trace
cuts vanish after tracing the color commutator, while the
crossed cuts give the actual joining product of commutators. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
set_option backward.isDefEq.respectTransparency false
variable {R:Type*}[CommRing R]
lemma pair_join{N:ℕ}(α:R)(C X Y:Mat N R):
 (∑p:Ix N,∑q:Ix N,kappa C p q*(trace (PE α p*X)*trace (PE α q*Y)))=
 trace (C*br X Y):=by
 rw [Finset.sum_comm]
 have H(q:Ix N):
   (∑p:Ix N,kappa C p q*(trace (PE α p*X)*trace (PE α q*Y)))=
     trace (br (E (d q)) C*X)*trace (PE α q*Y):=by
   simp only [kappa_p,←mul_assoc,←Finset.sum_mul]
   have D:=pe_selector α (br (E (d q)) C) (trace_br_zero _ _) (jRead X 1)
   have F:(∑p:Ix N,trace (E (d p)*br (E (d q)) C)*trace (PE α p*X))=
       ∑p:Ix N,trace (E (d p)*br (E (d q)) C)*trace (E p*X):=by
     simpa [jRead,smul_eq_mul] using D
   rw [F,fusion]
 simp_rw [H,trace_br_first]
 have D:=pe_selector α (br C X) (trace_br_zero _ _) (jRead Y 1)
 have F:(∑q:Ix N,trace (E (d q)*br C X)*trace (PE α q*Y))=
   ∑q:Ix N,trace (E (d q)*br C X)*trace (E q*Y):=by simpa [jRead,smul_eq_mul] using D
 rw [F,fusion,trace_br_first]
lemma pair_zero{N:ℕ}(α:R)(C:Mat N R):
 (∑p:Ix N,∑q:Ix N,kappa C p q*trace (PE α p*PE α q))=0:=by
 have D:=pair_sew α C 1 1
 simpa only [Matrix.mul_one,Matrix.one_mul,trace_br_zero,mul_comm (trace C) (trace (1:Mat N R)),sub_self] using D
def join2{K N:ℕ}(φ Z i j:Fin K):Poly K N:=trace (br (S φ) (S Z)*br (S i) (S j))
lemma pair_join_cut{K N:ℕ}(φ Z i j:Fin K):
 (∑p:Ix N,∑q:Ix N,kappa (br (S φ) (S Z)) p q*cut1 p i*cut1 q j)=
 join2 φ Z i j:=by
 unfold cut1 join2
 simpa only [mul_assoc] using pair_join (ic K N) (br (S φ) (S Z)) (S i) (S j)
lemma U2_T2{K:ℕ}(N:ℕ)(φ Z i j:Fin K):U2 φ Z (T2 N i j)=0:=by
 simp only [U2,d_T2,map_add,pd_smul,d_cut1,mul_add,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum,pair_zero,smul_zero,add_zero]
def join2Cut{K N:ℕ}(φ Z i j k l:Fin K):Poly K N:=
 δ φ i • δ Z k • join2 φ Z j l+
 δ φ i • δ Z l • join2 φ Z j k+
 δ φ j • δ Z k • join2 φ Z i l+
 δ φ j • δ Z l • join2 φ Z i k
lemma pair_cross{K:ℕ}(N:ℕ)(φ Z i j k l:Fin K):
 (∑p:Ix N,∑q:Ix N,kappa (br (S φ) (S Z)) p q*(pderiv (φ,p) (T2 N i j)*pderiv (Z,q) (T2 N k l)))=
 join2Cut φ Z i j k l:=by
 simp only [d_T2,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,Finset.sum_add_distrib,←Finset.smul_sum,←mul_assoc]
 simp_rw [pair_join_cut]
 unfold join2Cut;module
def pairCross{K N:ℕ}(φ Z:Fin K)(F G:Poly K N):Poly K N:=
 ∑p:Ix N,∑q:Ix N,kappa (br (S φ) (S Z)) p q*(pderiv (φ,p) F*pderiv (Z,q) G)
lemma U2_product{K N:ℕ}(φ Z:Fin K)(F G:Poly K N):
 U2 φ Z (F*G)=U2 φ Z F*G+pairCross φ Z F G+pairCross φ Z G F+F*U2 φ Z G:=by
 unfold U2 pairCross
 simp only [pderiv_mul,map_add,add_mul,mul_add,Finset.sum_add_distrib]
 have C (p q:Ix N):kappa (br (S φ) (S Z)) p q*
   (pderiv (Z,q) (pderiv (φ,p) F)*G)=
   (kappa (br (S φ) (S Z)) p q*pderiv (Z,q) (pderiv (φ,p) F))*G:=by ring
 have D(p q:Ix N):kappa (br (S φ) (S Z)) p q*
   (F*pderiv (Z,q) (pderiv (φ,p) G))=
   F*(kappa (br (S φ) (S Z)) p q*pderiv (Z,q) (pderiv (φ,p) G)):=by ring
 have E0(p q:Ix N):kappa (br (S φ) (S Z)) p q*
   (pderiv (Z,q) F*pderiv (φ,p) G)=
   kappa (br (S φ) (S Z)) p q*(pderiv (φ,p) G*pderiv (Z,q) F):=by ring
 simp_rw [C,D,E0,←Finset.sum_mul,←Finset.mul_sum]
 abel
theorem actual_U2_T22{K:ℕ}(N:ℕ)(φ Z i j k l:Fin K):
 U2 φ Z (T22 N i j k l)=join2Cut φ Z i j k l+join2Cut φ Z k l i j:=by
 rw [T22,U2_product,U2_T2,U2_T2,zero_mul,mul_zero,zero_add,add_zero]
 unfold pairCross
 rw [pair_cross,pair_cross]
#print axioms pair_join
#print axioms actual_U2_T22
end AdS5CFT4.SUSY.SU2TwoLoop
