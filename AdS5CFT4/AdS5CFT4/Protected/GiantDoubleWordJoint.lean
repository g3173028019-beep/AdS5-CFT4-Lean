import AdS5CFT4.Protected.GiantDoubleWordMeasure
import AdS5CFT4.Protected.GiantMarkedWordGram
/-! Actual product Gaussian of the brane Z and three independent
word flavors. The finite sum of true rank-two cofactor and word
pairing factors is the original joint Hilbert product, using an
actual L1 Fubini argument for every term. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset MvPolynomial MeasureTheory
open scoped Classical ComplexConjugate
variable {N:ℕ}
abbrev PairE(N:ℕ):=Exterior.Edge N×Exterior.Edge N
abbrev Carrier(N:ℕ):=Entries N×(WEdge N→ℂ)
def cofactorPair(p:PairE N):P N:=doubleCofactor p.1.1 p.1.2 p.2.1 p.2.2

def doubleLaw(N:ℕ):Measure (Carrier N):=
 (Gaussian.ensemble (Exterior.Edge N)).prod (Gaussian.ensemble (WEdge N))
def doubleMarked(Q:PairE N→WP N)(z:Carrier N):ℂ:=
 ∑p:PairE N,eval z.1 (cofactorPair p)*eval z.2 (Q p)
def doubleInner(Q R:PairE N→WP N):ℂ:=
 ∫z,conj (doubleMarked Q z)*doubleMarked R z ∂doubleLaw N

def doubleTerm(Q R:PairE N→WP N)(p q:PairE N)(z:Carrier N):ℂ:=
 (conj (eval z.1 (cofactorPair p))*eval z.1 (cofactorPair q))*
 (conj (eval z.2 (Q p))*eval z.2 (R q))

lemma double_measured_expand(Q R:PairE N→WP N)(z:Carrier N):
 conj (doubleMarked Q z)*doubleMarked R z=
 ∑p:PairE N,∑q:PairE N,doubleTerm Q R p q z:=by
 unfold doubleMarked doubleTerm
 rw [map_sum,sum_mul]
 simp_rw [mul_sum,map_mul]
 apply sum_congr rfl;intro p _
 apply sum_congr rfl;intro q _
 ring

lemma double_term_L1(Q R:PairE N→WP N)(p q:PairE N):
 Integrable (doubleTerm Q R p q) (doubleLaw N):=by
 let f:Entries N→ℂ:=fun z=>conj (eval z (cofactorPair p))*eval z (cofactorPair q)
 let g:(WEdge N→ℂ)→ℂ:=fun y=>conj (eval y (Q p))*eval y (R q)
 have F:Integrable f (Gaussian.ensemble (Exterior.Edge N)):=Gaussian.integrable_pair (cofactorPair p) (cofactorPair q)
 have G:Integrable g (Gaussian.ensemble (WEdge N)):=Gaussian.integrable_pair (Q p) (R q)
 change Integrable (fun z:Entries N×(WEdge N→ℂ)=>f z.1*g z.2)
   ((Gaussian.ensemble (Exterior.Edge N)).prod (Gaussian.ensemble (WEdge N)))
 exact Integrable.mul_prod (f:=f) (g:=g) F G

set_option maxHeartbeats 400000 in
lemma measured_double_term(Q R:PairE N→WP N)(p q:PairE N):
 (∫z,doubleTerm Q R p q z ∂doubleLaw N)=
 Gaussian.inner (cofactorPair p) (cofactorPair q)*Gaussian.inner (Q p) (R q):=by
 unfold doubleTerm doubleLaw Gaussian.inner
 exact integral_prod_mul
   (fun z:Entries N=>conj (eval z (cofactorPair p))*eval z (cofactorPair q))
   (fun y:WEdge N→ℂ=>conj (eval y (Q p))*eval y (R q))

set_option maxHeartbeats 600000 in
theorem actual_double_joint_gram(Q R:PairE N→WP N):
 doubleInner Q R=
 ∑p:PairE N,∑q:PairE N,Gaussian.inner (cofactorPair p) (cofactorPair q)*Gaussian.inner (Q p) (R q):=by
 unfold doubleInner
 simp_rw [double_measured_expand]
 rw [integral_finsetSum _ (fun p _=>integrable_finsetSum _ (fun q _=>double_term_L1 Q R p q))]
 simp_rw [integral_finsetSum _ (fun q _=>double_term_L1 Q R _ q),measured_double_term]

#print axioms actual_double_joint_gram
end AdS5CFT4.Protected.GiantCofactor
