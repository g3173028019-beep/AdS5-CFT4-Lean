import AdS5CFT4.Protected.TwoFormSourceCurl
import AdS5CFT4.Protected.IIBThreeFormHodge
/-! Exact oriented Euclidean five-dimensional inversion reflection on
the exterior two- and three-form basis. Its determinant sign is
implemented in the ten actual increasing pairs and complementary
triples. On the selected radial volume times a Euclidean boundary
self-dual/anti-self-dual plane, the orientation-reversing reflection
interchanges the complementary two-forms with a minus sign. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TwoFormSource
open Real VectorExchange MaxwellSource ProcaSource Finset
def rowPair:Fin 10→Five×Five:=![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def rowTriple:Fin 10→Five×Five×Five:=![(2,3,4),(1,3,4),(1,2,4),(1,2,3),(0,3,4),(0,2,4),(0,2,3),(0,1,4),(0,1,3),(0,1,2)]
def rowSign:Fin 10→ℤ:=![1,-1,1,-1,1,-1,1,1,-1,1]
def pairSlot(k:Fin 10):Finset Five:={(rowPair k).1,(rowPair k).2}
def tripleSlot(k:Fin 10):Finset Five:={(rowTriple k).1,(rowTriple k).2.1,(rowTriple k).2.2}
lemma actual_hodge_rows:∀k:Fin 10,(pairSlot k).card=2 ∧ (tripleSlot k).card=3 ∧
 tripleSlot k=(pairSlot k)ᶜ ∧ rowSign k=AdS5CFT4.Protected.KK.ThreeForm.sort5 (tripleSlot k) (pairSlot k):=by decide +kernel
def ref2(x:V)(i j a b:Five):ℝ:=ProcaSource.reflect x i a*ProcaSource.reflect x j b-ProcaSource.reflect x j a*ProcaSource.reflect x i b
def ref3(x:V)(i j a b c:Five):ℝ:=ProcaSource.reflect x 0 a*ref2 x i j b c-
 ProcaSource.reflect x 0 b*ref2 x i j a c+ProcaSource.reflect x 0 c*ref2 x i j a b
lemma actual_ref2(x:V)(i j a b:Five):minor2 x i j a b=ref2 x i j a b/(Q x 0)^2:=by
 unfold minor2 ref2 jac
 rw [sub_div]
 simp only [pow_two,div_mul_div_comm]
lemma actual_ref3(x:V)(i j a b c:Five):minor3 x i j a b c=ref3 x i j a b c/(Q x 0)^3:=by
 unfold minor3 ref3 jac
 simp only [actual_ref2,div_mul_div_comm]
 rw [show Q x 0^3=Q x 0*(Q x 0)^2 by ring,add_div,sub_div]
set_option maxHeartbeats 1400000 in
lemma reflection_12{x:V}(hz:0<x 0)(k:Fin 10):
 (rowSign k:ℝ)*ref3 x 1 2 (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2=
 -ref2 x 3 4 (rowPair k).1 (rowPair k).2:=by
 have h:=qpos hz (a:=0) rfl
 have E:Q x 0=x 0^2+x 1^2+x 2^2+x 3^2+x 4^2:=by simp [Q,Fin.sum_univ_five]
 fin_cases k <;>norm_num [rowPair,rowTriple,rowSign,ref3,ref2,ProcaSource.reflect,del] <;>
   field_simp [h.ne'] <;>try rw [E] <;>ring
set_option maxHeartbeats 1400000 in
lemma reflection_34{x:V}(hz:0<x 0)(k:Fin 10):
 (rowSign k:ℝ)*ref3 x 3 4 (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2=
 -ref2 x 1 2 (rowPair k).1 (rowPair k).2:=by
 have h:=qpos hz (a:=0) rfl
 have E:Q x 0=x 0^2+x 1^2+x 2^2+x 3^2+x 4^2:=by simp [Q,Fin.sum_univ_five]
 fin_cases k <;>norm_num [rowPair,rowTriple,rowSign,ref3,ref2,ProcaSource.reflect,del] <;>
   field_simp [h.ne'] <;>try rw [E] <;>ring
end AdS5CFT4.Protected.Witten.TwoFormSource
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.actual_hodge_rows
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.reflection_12
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.reflection_34
