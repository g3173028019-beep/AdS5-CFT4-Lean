import AdS5CFT4.Protected.AllBridgePolarizationChain

/-! Literal kth coefficient of the original anti-holomorphic
matrix polarization A†+tB, and its measured three-matrix
Gaussian integral. The transpose of every crossed bridge is
implemented by an actual involution on all ordered coordinate
tuples. No independence of the entries of a traceless matrix
is assumed: the original ensemble uses unconstrained entries. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Matrix Finset MeasureTheory
open scoped Classical ComplexConjugate
variable {N:ℕ}

def polarizedLine(S:P N)(A B:Mat N):Polynomial ℂ:=
 linePoly (fun e=>A e.1 e.2) (fun e=>conj (B e.2 e.1)) S
def multiShortPolar(k:ℕ)(S:P N)(A B:Mat N):ℂ:=conj ((polarizedLine S A B).coeff k)

theorem actual_k_polarization(k:ℕ)(S:P N)(A B:Mat N):
 multiShortPolar k S A B=
 (∑es:Fin k→Edge N,conj (eval (fun e=>A e.1 e.2) (seqDeriv ((List.ofFn es).map swapEdge) S))*
  (∏j:Fin k,B (es j).1 (es j).2))/(k.factorial:ℂ):=by
 have H:=literal_k_coefficient k S (fun e=>A e.1 e.2) (fun e=>conj (B e.2 e.1))
 have E:(k.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
 have C:(polarizedLine S A B).coeff k=
  (∑es:Fin k→Edge N,(∏j:Fin k,conj (B (es j).2 (es j).1))*eval (fun e=>A e.1 e.2) (seqDeriv (List.ofFn es) S))/(k.factorial:ℂ):=by
  apply (eq_div_iff E).2
  rw [mul_comm];exact H
 rw [multiShortPolar,C,map_div₀,map_natCast,map_sum]
 simp only [map_mul,map_prod,star_star]
 congr 1
 let R:(Fin k→Edge N)≃(Fin k→Edge N):=Equiv.piCongrRight (fun _=>Equiv.prodComm (Fin N) (Fin N))
 apply Fintype.sum_equiv R
 intro es
 have L:List.ofFn (R es)=(List.ofFn es).map swapEdge:=by
  change List.ofFn (fun j=>swapEdge (es j))=_
  exact List.ofFn_comp' es swapEdge
 -- The equivalence reverses the ordered edge tuple in both factors.
 rw [show List.ofFn (R es)=(List.ofFn es).map swapEdge from L,List.map_map]
 -- The remaining tuple is the original tuple (two swaps).
 simp only [Function.comp_def,swapEdge,Prod.eta,List.map_id']
 have D(j:Fin k):conj (conj (B (es j).2 (es j).1))=B (es j).2 (es j).1:=star_star _
 simp_rw [D]
 change (∏j:Fin k,B (es j).2 (es j).1)*_=_*(∏j:Fin k,B (es j).2 (es j).1)
 ring

lemma slotBMonomial_eval(z:Fin 3×Edge N→ℂ)(es:List (Edge N)):
 eval z (slotBMonomial es)=(es.map (fun e=>z (1,e))).prod:=by
 induction es with
 | nil=>simp [slotBMonomial]
 | cons e es IH=>simp [slotBMonomial,eval_slotTag,IH]

lemma slotBMonomial_tuple(z:Fin 3×Edge N→ℂ)(k:ℕ)(es:Fin k→Edge N):
 eval z (slotBMonomial (List.ofFn es))=∏j:Fin k,z (1,es j):=by
 rw [slotBMonomial_eval,←List.ofFn_comp']
 exact List.prod_ofFn

def rawTriMatrix(z:Fin 3×Edge N→ℂ)(a:Fin 3):Mat N:=fun i j=>z (a,(i,j))
def multiJoinDensity{k:ℕ}(z:Fin 3×Edge N→ℂ)(es:Fin k→Edge N)(S F G:P N):ℂ:=
 conj (eval z (multiJoinLeft (List.ofFn es) S F))*eval z (multiJoinRight (List.ofFn es) G)

lemma literal_multiJoinDensity(k:ℕ)(z:Fin 3×Edge N→ℂ)(es:Fin k→Edge N)(S F G:P N):
 multiJoinDensity z es S F G=
 (conj (eval (fun f=>z (0,f)) (seqDeriv ((List.ofFn es).map swapEdge) S))*(∏j:Fin k,z (1,es j)))*
 conj (eval (fun e=>∑a∈triB,z (a,e)) F)*eval (fun e=>∑a∈triA,z (a,e)) G:=by
 unfold multiJoinDensity multiJoinLeft multiJoinRight
 simp only [map_mul,eval_slotTag,eval_multiSpread,slotBMonomial_tuple]
 ring

theorem literal_all_bridge_raw_measure(k:ℕ)(S F G:P N):
 multiJoinedWick k S F G=∫z:Fin 3×Edge N→ℂ,
 multiShortPolar k S (rawTriMatrix z 0) (rawTriMatrix z 1)*
  conj (eval (fun e=>∑a∈triB,z (a,e)) F)*
  eval (fun e=>∑a∈triA,z (a,e)) G
  ∂Gaussian.ensemble (Fin 3×Edge N):=by
 unfold multiJoinedWick
 have H(es:Fin k→Edge N):Gaussian.inner (multiJoinLeft (List.ofFn es) S F) (multiJoinRight (List.ofFn es) G)=
  ∫z,multiJoinDensity z es S F G ∂Gaussian.ensemble (Fin 3×Edge N):=rfl
 have L(es:Fin k→Edge N):Integrable (fun z:Fin 3×Edge N→ℂ=>multiJoinDensity z es S F G) (Gaussian.ensemble (Fin 3×Edge N)):=
  Gaussian.integrable_pair _ _
 simp_rw [H]
 rw [←integral_finsetSum _ (fun es _=>L es),←integral_div]
 apply integral_congr_ae
 filter_upwards [] with z
 simp_rw [literal_multiJoinDensity,←sum_mul]
 rw [actual_k_polarization]
 unfold rawTriMatrix
 ring

#print axioms actual_k_polarization
#print axioms literal_multiJoinDensity
#print axioms literal_all_bridge_raw_measure
end AdS5CFT4.Protected.OneBridge
