import AdS5CFT4.Protected.InvariantGradientProjector
/-! A literal four-matrix independent Gaussian realization of the
one-exchanged-pair term of charged ppqq four-point functions.
Each long state is differentiated once in its cross slot, all
remaining legs stay in its original opposite bridge. Every
finite product pairing is absolutely integrable. -/
noncomputable section
namespace AdS5CFT4.Protected.InvariantGradient
open MvPolynomial Finset MeasureTheory
open AdS5CFT4.Protected.TraceSplit (P)
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate
variable {N:ℕ}
abbrev Edge(N:ℕ):=Fin N×Fin N
abbrev PairE(N:ℕ):=Edge N×Edge N
abbrev Inputs(N:ℕ):=Fin 4→(Edge N→ℂ)

def left(F H:P N)(e:PairE N):Fin 4→P N:=
 ![pderiv e.1 F,X e.1,pderiv e.2 H,X e.2]
def right(G K:P N)(e:PairE N):Fin 4→P N:=
 ![pderiv e.1 G,X e.2,pderiv e.2 K,X e.1]

def readPacket(A:PairE N→Fin 4→P N)(z:Inputs N):ℂ:=
 ∑e:PairE N,∏i:Fin 4, eval (z i) (A e i)
def law(N:ℕ):Measure (Inputs N):=
 Measure.pi (fun _:Fin 4=>Gaussian.ensemble (Edge N))
def innerPacket(A B:PairE N→Fin 4→P N):ℂ:=
 ∫z,conj (readPacket A z)*readPacket B z ∂law N

lemma packet_expand(A B:PairE N→Fin 4→P N)(z:Inputs N):
 conj (readPacket A z)*readPacket B z=
 ∑e:PairE N,∑f:PairE N,∏i:Fin 4,conj (eval (z i) (A e i))*eval (z i) (B f i):=by
 unfold readPacket
 rw [map_sum,sum_mul]
 simp_rw [mul_sum,map_prod,←prod_mul_distrib]

set_option maxHeartbeats 500000 in
lemma term_L1(A B:PairE N→Fin 4→P N)(e f:PairE N):
 Integrable (fun z:Inputs N=>∏i:Fin 4,conj (eval (z i) (A e i))*eval (z i) (B f i)) (law N):=by
 unfold law
 exact Integrable.fintype_prod (f:=fun (i:Fin 4) (w:Edge N→ℂ)=>conj (eval w (A e i))*eval w (B f i))
   (μ:=fun _=>Gaussian.ensemble (Edge N)) (fun i=>Gaussian.integrable_pair (A e i) (B f i))

set_option maxHeartbeats 500000 in
lemma measured_term(A B:PairE N→Fin 4→P N)(e f:PairE N):
 (∫z:Inputs N,∏i:Fin 4,conj (eval (z i) (A e i))*eval (z i) (B f i) ∂law N)=
 ∏i:Fin 4,Gaussian.inner (A e i) (B f i):=by
 unfold law Gaussian.inner
 exact integral_fintype_prod_eq_prod
   (μ:=fun _:Fin 4=>Gaussian.ensemble (Edge N))
   (fun (i:Fin 4) (w:Edge N→ℂ)=>conj (eval w (A e i))*eval w (B f i))

theorem actual_packet(A B:PairE N→Fin 4→P N):
 innerPacket A B=∑e:PairE N,∑f:PairE N,∏i:Fin 4,Gaussian.inner (A e i) (B f i):=by
 unfold innerPacket
 simp_rw [packet_expand]
 rw [integral_finsetSum _ (fun e _=>integrable_finsetSum _ (fun f _=>term_L1 A B e f))]
 simp_rw [integral_finsetSum _ (fun f _=>term_L1 A B _ f),measured_term]

lemma unit_coordinate(i j:Edge N):Gaussian.inner (X i:P N) (X j)=(if i=j then 1 else 0):=by
 rw [←mul_one (X i),actual_adjoint,pderiv_X]
 by_cases H:i=j
 · subst j
   simp [Gaussian.inner_coeff,Gaussian.multiplicity]
 · simp [Pi.single_apply,H,Ne.symm H,Gaussian.inner_coeff]

lemma single_term(F G H K:P N)(e f:PairE N):
 (∏i:Fin 4,Gaussian.inner (left F H e i) (right G K f i))=
 if f=(e.2,e.1) then
  Gaussian.inner (pderiv e.1 F) (pderiv e.2 G)*
  Gaussian.inner (pderiv e.2 H) (pderiv e.1 K) else 0:=by
 by_cases A:e.1=f.2
 · by_cases B:e.2=f.1
   · have H:f=(e.2,e.1):=Prod.ext B.symm A.symm
     subst f
     simp [left,right,Fin.prod_univ_succ,unit_coordinate]
   · have H:f≠(e.2,e.1):=fun Q=>B (congrArg Prod.fst Q).symm
     rw [if_neg H]
     simp [left,right,Fin.prod_univ_succ,unit_coordinate,A,B,Ne.symm B]
 · have H:f≠(e.2,e.1):=fun Q=>A (congrArg Prod.snd Q).symm
   rw [if_neg H]
   simp [left,right,Fin.prod_univ_succ,unit_coordinate,A,Ne.symm A]

theorem actual_one_exchange(F G H K:P N):
 innerPacket (left F H) (right G K)=
 ∑e:PairE N,g F G e.1.1 e.1.2 e.2.1 e.2.2*g H K e.2.1 e.2.2 e.1.1 e.1.2:=by
 rw [actual_packet]
 simp_rw [single_term]
 apply sum_congr rfl
 intro e _
 rw [sum_eq_single (e.2,e.1)]
 · simp [g]
 · intro f _ H;simp [H]
 · simp

#print axioms actual_packet
#print axioms actual_one_exchange
end AdS5CFT4.Protected.InvariantGradient
