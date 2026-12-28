import AdS5CFT4.SUSY.SU2TwoLoopProjectedSew
import AdS5CFT4.SUSY.SL2FiniteTrace4Deriv
/-! Actual third coordinate derivative of a literal SU(N)
four-letter trace, with all 24 possible ordered derivative
cuts and no counting of a repeated input as independent. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def d3{K N:ℕ}(a b c:Fin K)(p q r:Ix N)(F:Poly K N):Poly K N:=
 pderiv (c,r) (pderiv (b,q) (pderiv (a,p) F))
def t1{K N:ℕ}(a:Fin K)(p q r:Ix N):Poly K N:=
 trace (PE (ic K N) p*S a*PE (ic K N) q*PE (ic K N) r)
def t2{K N:ℕ}(a:Fin K)(p q r:Ix N):Poly K N:=
 trace (PE (ic K N) p*PE (ic K N) q*S a*PE (ic K N) r)
def t3{K N:ℕ}(a:Fin K)(p q r:Ix N):Poly K N:=
 trace (PE (ic K N) p*PE (ic K N) q*PE (ic K N) r*S a)
def dCut{K N:ℕ}(b c:Fin K)(p q r:Ix N)(i j k:Fin K):Poly K N:=
 δ b i • (δ c j • t3 k p q r+δ c k • t2 j p q r)+
 δ b j • (δ c i • t3 k p r q+δ c k • t1 i p q r)+
 δ b k • (δ c i • t2 j p r q+δ c j • t1 i p r q)
lemma actual_third_cut{K N:ℕ}(b c:Fin K)(p q r:Ix N)(i j k:Fin K):
 pderiv (c,r) (pderiv (b,q) (cut3 p i j k))=dCut b c p q r i j k:=by
 rw [d_cut3]
 simp only [map_add,pd_smul,dm_trace,dm_mul,dm_PE,dm_S,
   zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_add,Matrix.add_mul,
   smul_mul_assoc,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,dCut,t1,t2,t3]
theorem actual_d3{K:ℕ}(N:ℕ)(a b c:Fin K)(p q r:Ix N)(i j k l:Fin K):
 d3 a b c p q r (T4 N i j k l)=
 δ a i • dCut b c p q r j k l+δ a j • dCut b c p q r k l i+
 δ a k • dCut b c p q r l i j+δ a l • dCut b c p q r i j k:=by
 simp only [d3,d_T4,map_add,pd_smul,actual_third_cut]
#print axioms actual_d3
end AdS5CFT4.SUSY.SU2TwoLoop
