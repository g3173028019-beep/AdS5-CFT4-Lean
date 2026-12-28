import AdS5CFT4.Protected.ThreeEdgeWeightedJoin
import AdS5CFT4.Protected.MixedKKMeasuredMetric

/-! All physical three-vertex flavor factors from the actual original
three-edge complex Gaussian with six flavor copies. Incoming/outgoing
edge weights are assigned to actual field insertions so that the
Hermitian Gaussian cross pair is the physical complex-bilinear null
polarization contraction. Color coefficients remain exact finite-rank
three-edge joins, not assumed planar three-point formulas. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeEdgeAngular
open MvPolynomial Finset MeasureTheory OneBridge RoundFive KK.Polarization MixedExchange
open AdS5CFT4.Protected.WickReal.Frame (pairing)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def leftSources(a b:Six):Fin 3→Six:=fun i=>if i=0 then bar a else bar b
def rightSources(a c:Six):Fin 3→Six:=fun i=>if i=1 then a else c
lemma metric0(a b c:Six):flavorMetric (leftSources a b) (rightSources a c) 0=scalar a c:=by
 unfold flavorMetric leftSources rightSources pairing bar scalar;simp
lemma metric1(a b c:Six):flavorMetric (leftSources a b) (rightSources a c) 1=scalar b a:=by
 unfold flavorMetric leftSources rightSources pairing bar scalar;simp
lemma metric2(a b c:Six):flavorMetric (leftSources a b) (rightSources a c) 2=scalar b c:=by
 unfold flavorMetric leftSources rightSources pairing bar scalar;simp

def physicalPair(a b c:Six)(es:List (Edge N))(S F G:Col N):ℂ:=Gaussian.inner
 (edgeLift (leftSources a b) (multiJoinLeft es S F))
 (edgeLift (rightSources a c) (multiJoinRight es G))

def physicalThree(a b c:Six)(k:ℕ)(S F G:Col N):ℂ:=
 (∑es:Fin k→Edge N,physicalPair a b c (List.ofFn es) S F G)/(k.factorial:ℂ)

theorem actual_flavor_factor(a b c:Six)(es:List (Edge N))(S F G:Col N)(s p:ℕ)(HS:S.IsHomogeneous s)(HF:F.IsHomogeneous p):
 physicalPair a b c es S F G=scalar a c^(s-es.length)*scalar b a^es.length*scalar b c^(p-es.length)*
 Gaussian.inner (multiJoinLeft es S F) (multiJoinRight es G):=by
 rw [physicalPair,exact_edge_Gaussian,actual_scaled_join _ _ _ _ _ _ _ HS HF,metric0,metric1,metric2]

theorem all_three_flavor(a b c:Six)(k:ℕ)(S F G:Col N)(s p:ℕ)(HS:S.IsHomogeneous s)(HF:F.IsHomogeneous p):
 physicalThree a b c k S F G=scalar a c^(s-k)*scalar b a^k*scalar b c^(p-k)*multiJoinedWick k S F G:=by
 unfold physicalThree multiJoinedWick
 simp_rw [actual_flavor_factor a b c _ _ _ _ s p HS HF,List.length_ofFn,←Finset.mul_sum];ring

/-- This is the original weighted matrix evaluation inside the actual
six-flavor probability space, before reducing any color derivative
or angular tensor. No independent trace-variable law is introduced. -/
def literalLeft(a b:Six)(es:List (Edge N))(S F:Col N)(z:Axis×(Fin 3×Edge N)→ℂ):ℂ:=
 eval (fun e=>∑i:Axis,leftSources a b e.1 i*z (i,e)) (multiJoinLeft es S F)
def literalRight(a c:Six)(es:List (Edge N))(G:Col N)(z:Axis×(Fin 3×Edge N)→ℂ):ℂ:=
 eval (fun e=>∑i:Axis,rightSources a c e.1 i*z (i,e)) (multiJoinRight es G)

theorem literal_measured_pair(a b c:Six)(es:List (Edge N))(S F G:Col N):
 physicalPair a b c es S F G=∫z:Axis×(Fin 3×Edge N)→ℂ,conj (literalLeft a b es S F z)*literalRight a c es G z ∂Gaussian.ensemble (Axis×(Fin 3×Edge N)):=by
 unfold physicalPair Gaussian.inner literalLeft literalRight;simp_rw [physical_edge_eval]

#print axioms all_three_flavor
#print axioms literal_measured_pair
end AdS5CFT4.Protected.ThreeEdgeAngular
