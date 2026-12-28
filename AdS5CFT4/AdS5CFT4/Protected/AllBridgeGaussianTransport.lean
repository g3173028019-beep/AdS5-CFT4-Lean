import AdS5CFT4.Protected.AllBridgeCrossDerivatives

/-! True arbitrary-order transport through the original three independent
complex Gaussian matrix slots. Every extra bridge is a literal creation
coordinate in slot B, so repeated measured Wick adjoints produce
one further derivative of the second incoming polynomial; the first
incoming slot A is not touched. No truncation in color rank or bridge
number is made. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset Matrix
open AdS5CFT4.Protected.WickReal.Frame (lift adjointRows measured_lift_adjoint)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_conj inner_sum_left)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def slotBMonomial:List (Edge N)→PMulti N (Fin 3)
 | []=>1
 | e::es=>slotTag 1 (X e)*slotBMonomial es
def multiJoinLeft(es:List (Edge N))(S F:P N):PMulti N (Fin 3):=
 slotTag 0 (seqDeriv (es.map swapEdge) S)*multiSpread triB F
def multiJoinRight(es:List (Edge N))(G:P N):PMulti N (Fin 3):=
 slotBMonomial es*multiSpread triA G

lemma transport_slotB_creator(e:Edge N)(F G:PMulti N (Fin 3)):
 Gaussian.inner F (slotTag 1 (X e)*G)=Gaussian.inner (pderiv (1,e) F) G:=by
 rw [←inner_conj,slotTag_X,actual_adjoint,inner_conj]

lemma transport_slotB_sequence(es:List (Edge N))(Q F:P N)(G:PMulti N (Fin 3)):
 Gaussian.inner (slotTag 0 Q*multiSpread triB F) (slotBMonomial es*G)=
 Gaussian.inner (slotTag 0 Q*multiSpread triB (seqDeriv es F)) G:=by
 induction es generalizing F with
 | nil=>simp [slotBMonomial,seqDeriv]
 | cons e es IH=>
   rw [slotBMonomial,mul_assoc,transport_slotB_creator,pderiv_mul,
    slotTag_diff 1 0 (by decide),zero_mul,zero_add,multi_spread_diff triB (1:Fin 3) (by decide),IH,seqDeriv]

theorem actual_multiJoinPair(es:List (Edge N))(S F G:P N):
 Gaussian.inner (multiJoinLeft es S F) (multiJoinRight es G)=
 Gaussian.inner (seqDeriv (es.map swapEdge) S*seqDeriv es F) G:=by
 rw [multiJoinLeft,multiJoinRight,transport_slotB_sequence,←inner_conj,multiSpread_lift,measured_lift_adjoint,map_mul,
    triA_erase_tag,triA_erase_triB,inner_conj]

/-- k! divides the ordered polarization count; its analytic
interpretation as the actual kth directional coefficient and the
literal integral are established in the subsequent leaves. -/
def multiJoinedWick(k:ℕ)(S F G:P N):ℂ:=
 (∑es:Fin k→Edge N,Gaussian.inner (multiJoinLeft (List.ofFn es) S F) (multiJoinRight (List.ofFn es) G))/(k.factorial:ℂ)

theorem actual_ordered_gaussian_join(k:ℕ)(S F G:P N):
 multiJoinedWick k S F G=Gaussian.inner (orderedCross k S F) G/(k.factorial:ℂ):=by
 unfold multiJoinedWick orderedCross
 simp_rw [actual_multiJoinPair,inner_sum_left]

#print axioms transport_slotB_sequence
#print axioms actual_multiJoinPair
#print axioms actual_ordered_gaussian_join
end AdS5CFT4.Protected.OneBridge
