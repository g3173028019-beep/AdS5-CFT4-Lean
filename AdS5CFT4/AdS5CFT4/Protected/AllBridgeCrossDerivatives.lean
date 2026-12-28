import AdS5CFT4.Protected.SingleBridgePolarization
import AdS5CFT4.Protected.TraceWordLaplace

/-! All ordered crossed k-fold derivatives of actual holomorphic
matrix polynomials. The original traced Laplacian commutes with
every coordinate derivative. Therefore if both incoming states
are true Laplacian-ground SPOs, repeated Laplace contraction
retains only cross terms at each step, not just at k=1. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (lap)
open AdS5CFT4.Protected.SingleParticle (lapLin)
open scoped Classical
variable {N:ℕ}

def seqDeriv:List (Edge N)→P N→P N
 | [],F=>F
 | e::es,F=>seqDeriv es (pderiv e F)

def orderedCross(k:ℕ)(F G:P N):P N:=
 ∑es:Fin k→Edge N,seqDeriv ((List.ofFn es).map swapEdge) F*seqDeriv (List.ofFn es) G

lemma tuple_sum_succ{α R:Type*}[Fintype α][AddCommMonoid R](k:ℕ)(f:(Fin (k+1)→α)→R):
 (∑e,f e)=∑a:α,∑t:Fin k→α,f (Fin.cons a t):=by
 let E:=Fin.consEquiv (fun _ : Fin (k+1)=>α)
 have H:=Fintype.sum_equiv E (fun z:α×(Fin k→α)=>f (Fin.cons z.1 z.2)) f (fun z=>rfl)
 rw [Fintype.sum_prod_type] at H
 exact H.symm

lemma ordered_cross_zero(F G:P N):orderedCross 0 F G=F*G:=by
 unfold orderedCross
 simp only [List.ofFn_zero,List.map_nil,seqDeriv,Finset.sum_const,Fintype.card_fin,Finset.card_univ]
 simp

lemma ordered_cross_succ(k:ℕ)(F G:P N):
 orderedCross (k+1) F G=∑e:Edge N,orderedCross k (pderiv (swapEdge e) F) (pderiv e G):=by
 unfold orderedCross
 rw [tuple_sum_succ k]
 simp only [List.ofFn_cons,List.map_cons,seqDeriv]

lemma lap_derivative_comm(e:Edge N)(F:P N):lap (pderiv e F)=pderiv e (lap F):=by
 unfold lap
 simp only [map_sum]
 apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
 rw [pderiv_comm (i,j) e F,pderiv_comm (j,i) e (pderiv (i,j) F)]

lemma lap_seq_derivative_comm(es:List (Edge N))(F:P N):lap (seqDeriv es F)=seqDeriv es (lap F):=by
 induction es generalizing F with
 | nil=>rfl
 | cons e es IH=>rw [seqDeriv,IH,lap_derivative_comm,seqDeriv]

lemma lap_sum_measure{α:Type*}(s:Finset α)(F:α→P N):
 lap (∑i∈s,F i)=∑i∈s,lap (F i):=by exact map_sum (lapLin N) F s

theorem lap_advance(k:ℕ)(F G:P N)(hf:lap F=0)(hg:lap G=0):
 lap (orderedCross k F G)=C (2:ℂ)*orderedCross (k+1) F G:=by
 induction k generalizing F G with
 | zero=>
   rw [ordered_cross_zero,lap_product,hf,hg,zero_mul,mul_zero,zero_add,add_zero,ordered_cross_succ]
   simp only [ordered_cross_zero,Fintype.sum_prod_type]
   rw [show (C (2:ℂ):P N)=2 by exact map_ofNat C 2,sum_comm]
   rfl
 | succ k IH=>
   rw [ordered_cross_succ,lap_sum_measure]
   have H(e:Edge N):lap (pderiv (swapEdge e) F)=0:=by rw [lap_derivative_comm,hf,map_zero]
   have J(e:Edge N):lap (pderiv e G)=0:=by rw [lap_derivative_comm,hg,map_zero]
   simp_rw [IH _ _ (H _) (J _)]
   rw [←mul_sum,←ordered_cross_succ]

def iterLap:ℕ→P N→P N
 | 0,F=>F
 | k+1,F=>lap (iterLap k F)

/-- All same-source terms vanish at EVERY order, since the true
holomorphic derivatives preserve the Laplacian kernel. -/
theorem iter_lap_cross(k:ℕ)(F G:P N)(hf:lap F=0)(hg:lap G=0):
 iterLap k (F*G)=C ((2:ℂ)^k)*orderedCross k F G:=by
 induction k with
 | zero=>simp [iterLap,ordered_cross_zero]
 | succ k IH=>
   rw [iterLap,IH,lap_scale,lap_advance k F G hf hg,←mul_assoc,←map_mul,pow_succ]

#print axioms ordered_cross_succ
#print axioms lap_derivative_comm
#print axioms lap_advance
#print axioms iter_lap_cross
end AdS5CFT4.Protected.OneBridge
