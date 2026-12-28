import AdS5CFT4.SUSY.SU2TwoLoopTraceDeriv
import AdS5CFT4.SUSY.SL2FiniteDoubleDeriv
/-! True third derivative of two independent length-two
traces. The same-color coordinates in each trace are shared,
so two derivatives may hit either ordering of the two letters.
All pure third derivatives vanish, leaving the six genuine
2+1 partitions of the derivative labels. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def dt2{K N:ℕ}(a:Fin K)(p:Ix N)(i j:Fin K):Poly K N:=
 δ a i • cut1 p j+δ a j • cut1 p i
def dt2t2{K N:ℕ}(a b:Fin K)(p q:Ix N)(i j:Fin K):Poly K N:=
 (δ a i*δ b j+δ a j*δ b i) • trace (PE (ic K N) p*PE (ic K N) q)
lemma d_T2_as{K N:ℕ}(a:Fin K)(p:Ix N)(i j:Fin K):
 pderiv (a,p) (T2 N i j)=dt2 a p i j:=d_T2 N a p i j
lemma dt2_deriv{K N:ℕ}(a b:Fin K)(p q:Ix N)(i j:Fin K):
 pderiv (b,q) (dt2 a p i j)=dt2t2 a b p q i j:=by
 simp only [dt2,map_add,pd_smul,d_cut1,smul_smul,dt2t2,add_smul]
lemma dt2t2_constant{K N:ℕ}(a b c:Fin K)(p q r:Ix N)(i j:Fin K):
 pderiv (c,r) (dt2t2 a b p q i j)=0:=by
 simp only [dt2t2,pd_smul,dm_trace,dm_mul,dm_PE,zero_mul,Matrix.mul_zero,zero_add,Matrix.trace_zero,smul_zero]
theorem third_double{K:ℕ}(N:ℕ)(a b c:Fin K)(p q r:Ix N)(i j k l:Fin K):
 d3 a b c p q r (T22 N i j k l)=
 dt2t2 a b p q i j*dt2 c r k l+dt2t2 a c p r i j*dt2 b q k l+
 dt2t2 b c q r i j*dt2 a p k l+
 dt2t2 a b p q k l*dt2 c r i j+dt2t2 a c p r k l*dt2 b q i j+
 dt2t2 b c q r k l*dt2 a p i j:=by
 simp only [d3,T22,pderiv_mul,map_add,d_T2_as,dt2_deriv,dt2t2_constant,
   zero_mul,mul_zero,zero_add,add_zero]
 ring
#print axioms third_double
end AdS5CFT4.SUSY.SU2TwoLoop
