import AdS5CFT4.Protected.CenterGroundProjection
import AdS5CFT4.Protected.CubicShortRaiseMeasure
import AdS5CFT4.Protected.TraceWordJoin

/-! A single line joining the two incoming arbitrary protected
 polynomials, and all remaining lines to the outgoing state.
 The actual independent three-matrix Gaussian pairing becomes
 the inner product of the true crossed-gradient join of the two
 incoming states with the outgoing state. This is the full
 degree-independent operator identity, not a trace-counting ansatz. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset Matrix MeasureTheory
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open AdS5CFT4.Protected.SingleParticle (traceGradient)
open AdS5CFT4.Protected.WickReal.Frame (lift adjointRows measured_lift_adjoint)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_conj inner_sum_left)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def joinLeft(e:Edge N)(S F:P N):PMulti N (Fin 3):=
 slotTag 0 (pderiv (swapEdge e) S)*multiSpread triB F

def joinRight(e:Edge N)(G:P N):PMulti N (Fin 3):=
 slotTag 1 (X e)*multiSpread triA G

def joinFlavorPair(e:Edge N)(S F G:P N):ℂ:=Gaussian.inner (joinLeft e S F) (joinRight e G)

def joinedWick(S F G:P N):ℂ:=∑e:Edge N,joinFlavorPair e S F G

lemma triA_erase_tag(Q:P N):lift (adjointRows (multiRows (N:=N) triA)) (slotTag 0 Q)=Q:=by
 have H:(lift (adjointRows (multiRows (N:=N) triA))).comp (slotTag 0)=AlgHom.id ℂ (P N):=by
  apply MvPolynomial.algHom_ext;intro e
  change lift (adjointRows (multiRows triA)) (slotTag 0 (X e))=X e
  rw [slotTag_X,multi_adjoint_coordinate]
  simp [triA]
 exact congrArg (fun f:P N→ₐ[ℂ] P N=>f Q) H

lemma triA_erase_triB(Q:P N):lift (adjointRows (multiRows (N:=N) triA)) (multiSpread triB Q)=Q:=by
 have H:(lift (adjointRows (multiRows (N:=N) triA))).comp (multiSpread triB)=AlgHom.id ℂ (P N):=by
  apply MvPolynomial.algHom_ext;intro e
  change lift (adjointRows (multiRows triA)) (multiSpread triB (X e))=X e
  rw [multiSpread_X,map_sum]
  simp_rw [multi_adjoint_coordinate]
  simp [triA,triB]
 exact congrArg (fun f:P N→ₐ[ℂ] P N=>f Q) H

theorem actual_joinFlavorPair(e:Edge N)(S F G:P N):
 joinFlavorPair e S F G=Gaussian.inner (pderiv (swapEdge e) S*pderiv e F) G:=by
 unfold joinFlavorPair joinLeft joinRight
 rw [←inner_conj,slotTag_X,actual_adjoint,pderiv_mul,
  slotTag_diff 1 0 (by decide),zero_mul,zero_add,multi_spread_diff triB (1:Fin 3) (by decide)]
 rw [multiSpread_lift,measured_lift_adjoint,map_mul,triA_erase_tag,triA_erase_triB,inner_conj]

theorem actual_joined_Wick(S F G:P N):joinedWick S F G=Gaussian.inner (traceGradient S F) G:=by
 unfold joinedWick traceGradient
 simp_rw [actual_joinFlavorPair,Fintype.sum_prod_type,inner_sum_left]
 rw [sum_comm]
 rfl

lemma eval_ground_center(F:P N)(h:centerDeriv F=0)(z:Edge N→ℂ):
 eval z F=eval (fun e=>tracelessPart (fun i j=>z (i,j)) e.1 e.2) F:=by
 have H:=Traceless.eval_project F (fun i j=>z (i,j))
 rw [center_ground_fixed F h] at H
 exact H

def rawTri(z:Fin 3×Edge N→ℂ)(a:Fin 3):Edge N→ℂ:=fun e=>z (a,e)

def joinedDensity(z:Fin 3×Edge N→ℂ)(e:Edge N)(S F G:P N):ℂ:=
 conj (eval z (joinLeft e S F))*eval z (joinRight e G)

theorem literal_joined_density(z:Fin 3×Edge N→ℂ)(S F G:P N)(hS:centerDeriv S=0):
 (∑e:Edge N,joinedDensity z e S F G)=
 (∑e:Edge N,conj (eval (fun f=>triCenter z 0 f.1 f.2) (pderiv (swapEdge e) S))*triCenter z 1 e.1 e.2)*
  conj (eval (fun e=>∑a∈triB,z (a,e)) F)*eval (fun e=>∑a∈triA,z (a,e)) G:=by
 let L:ℂ:=eval (fun e=>∑a∈triB,z (a,e)) F
 let R:ℂ:=eval (fun e=>∑a∈triA,z (a,e)) G
 have E(e:Edge N):joinedDensity z e S F G=
  (conj (eval (fun f=>z (0,f)) (pderiv (swapEdge e) S))*z (1,e))*conj L*R:=by
  unfold joinedDensity joinLeft joinRight
  simp only [map_mul,eval_slotTag,eval_multiSpread]
  unfold L R;rw [eval_X];ring
 simp_rw [E,←sum_mul]
 have H(e:Edge N):eval (fun f=>z (0,f)) (pderiv (swapEdge e) S)=
  eval (fun f=>triCenter z 0 f.1 f.2) (pderiv (swapEdge e) S):=
  eval_ground_center _ (ground_pderiv _ _ hS) _
 simp_rw [H]
 -- The one B insertion is the full center-ground short derivative.
 have T:∑i:Fin N,eval (fun f=>triCenter z 0 f.1 f.2) (pderiv (i,i) S)=0:=by
  rw [←map_sum]
  change eval _ (centerDeriv S)=0
  rw [hS,map_zero]
 have K: (∑e:Edge N,conj (eval (fun f=>triCenter z 0 f.1 f.2) (pderiv (swapEdge e) S))*z (1,e))=
  (∑e:Edge N,conj (eval (fun f=>triCenter z 0 f.1 f.2) (pderiv (swapEdge e) S))*triCenter z 1 e.1 e.2):=by
  let B:Mat N:=fun i j=>z (1,(i,j))
  let c:ℂ:=Matrix.trace B/N
  have H1(e:Edge N):triCenter z 1 e.1 e.2=z (1,e)-c*(1:Mat N) e.1 e.2:=by
   change tracelessPart B e.1 e.2=_
   rw [tracelessPart,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [H1,mul_sub]
  rw [sum_sub_distrib]
  symm;apply sub_eq_self.mpr
  rw [Fintype.sum_prod_type]
  have Q(i:Fin N):(∑j:Fin N,conj (eval (fun f=>triCenter z 0 f.1 f.2) (pderiv (j,i) S))*(c*(1:Mat N) i j))=
    conj (eval (fun f=>triCenter z 0 f.1 f.2) (pderiv (i,i) S))*c:=by
   rw [sum_eq_single i]
   · simp
   · intro j hj hji;simp [Matrix.one_apply_ne (Ne.symm hji)]
   · simp
  change (∑i:Fin N,∑j:Fin N,conj (eval (fun f=>triCenter z 0 f.1 f.2) (pderiv (j,i) S))*(c*(1:Mat N) i j))=0
  have U:(∑i:Fin N,conj (eval (fun f=>triCenter z 0 f.1 f.2) (pderiv (i,i) S)))=0:=by
   rw [←map_sum,T,map_zero]
  simp only [Q,←sum_mul,U,zero_mul]

 rw [K]

theorem literal_joined_Wick(S F G:P N)(hS:centerDeriv S=0):joinedWick S F G=
 ∫z:Fin 3×Edge N→ℂ,
 (∑e:Edge N,conj (eval (fun f=>triCenter z 0 f.1 f.2) (pderiv (swapEdge e) S))*triCenter z 1 e.1 e.2)*
  conj (eval (fun e=>∑a∈triB,z (a,e)) F)*eval (fun e=>∑a∈triA,z (a,e)) G
  ∂Gaussian.ensemble (Fin 3×Edge N):=by
 unfold joinedWick
 have H(e:Edge N):joinFlavorPair e S F G=∫z,joinedDensity z e S F G ∂Gaussian.ensemble (Fin 3×Edge N):=rfl
 have L(e:Edge N):Integrable (fun z:Fin 3×Edge N→ℂ=>joinedDensity z e S F G) (Gaussian.ensemble (Fin 3×Edge N)):=Gaussian.integrable_pair _ _
 simp_rw [H]
 rw [←integral_finsetSum _ (fun e _=>L e)]
 apply integral_congr_ae
 filter_upwards [] with z
 exact literal_joined_density z S F G hS

#print axioms actual_joined_Wick
#print axioms literal_joined_Wick
end AdS5CFT4.Protected.OneBridge
