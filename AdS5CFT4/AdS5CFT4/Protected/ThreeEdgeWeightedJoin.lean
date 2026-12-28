import AdS5CFT4.Protected.ThreeEdgeFlavorTransport
import AdS5CFT4.Protected.AllBridgePolarizationMeasure

/-! The actual three-independent-edge Gaussian join preserves exactly
the bridge powers under arbitrary flavor rescalings. Slot 1 is removed
by literal measured annihilation, then the weighted adjoint of the
other two slots reads the true homogeneous derivative factors. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeEdgeAngular
open MvPolynomial Finset OneBridge
open AdS5CFT4.Protected.WickReal.Frame (lift adjointRows creation lift_X measured_lift_adjoint inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}
abbrev Col(N:ℕ):=MvPolynomial (Edge N) ℂ
abbrev Joint(N:ℕ):=MvPolynomial (Fin 3×Edge N) ℂ

def weightedRows(c:Fin 3→ℂ)(e:Edge N)(j:Fin 3×Edge N):ℂ:=if j.1∈triA ∧ j.2=e then c j.1 else 0
lemma scaledSpread(c:Fin 3→ℂ)(G:Col N):scaleSlots c (multiSpread (N:=N) triA G)=lift (weightedRows (N:=N) c) G:=by
 have E:(scaleSlots c :Joint N→ₐ[ℂ]Joint N).comp (multiSpread (N:=N) triA)=lift (weightedRows (N:=N) c):=by
  apply MvPolynomial.algHom_ext;intro e
  simp only [AlgHom.comp_apply,multiSpread_X,map_sum,scaleSlots,aeval_X,lift_X,creation]
  rw [Fintype.sum_prod_type]
  have H(a:Fin 3):(∑f:Edge N,C (weightedRows (N:=N) c e (a,f))*X (a,f):Joint N)=if a∈triA then C (c a)*X (a,e) else 0:=by
   by_cases h:a∈triA
   · rw [sum_eq_single e]
     · simp [weightedRows,h]
     · intro f hf hne;simp [weightedRows,h,hne]
     · simp
   · simp [weightedRows,h]
  simp_rw [H]
  simp [sum_filter]
 exact congrArg (fun f:Col N→ₐ[ℂ]Joint N=>f G) E

lemma weighted_adjoint_coordinate(c:Fin 3→ℂ)(a:Fin 3)(e:Edge N):
 lift (adjointRows (weightedRows (N:=N) c)) (X (a,e))=if a∈triA then C (conj (c a))*X e else 0:=by
 rw [lift_X,creation]
 by_cases h:a∈triA
 · rw [sum_eq_single e]
   · simp [adjointRows,weightedRows,h]
   · intro j hj hne;simp [adjointRows,weightedRows,h,Ne.symm hne]
   · simp
 · simp [adjointRows,weightedRows,h]

lemma adjoint_tag(c:Fin 3→ℂ)(Q:Col N):lift (adjointRows (weightedRows (N:=N) c)) (slotTag (N:=N) 0 Q)=S5Packet.scale (conj (c 0)) Q:=by
 have H:((lift (adjointRows (weightedRows (N:=N) c))):Joint N→ₐ[ℂ]Col N).comp (slotTag (N:=N) 0)=S5Packet.scale (conj (c 0)):=by
  apply MvPolynomial.algHom_ext;intro e
  rw [AlgHom.comp_apply,slotTag_X,weighted_adjoint_coordinate]
  simp [triA,S5Packet.scale]
 exact congrArg (fun f:Col N→ₐ[ℂ]Col N=>f Q) H
lemma adjoint_spread(c:Fin 3→ℂ)(Q:Col N):lift (adjointRows (weightedRows (N:=N) c)) (multiSpread (N:=N) triB Q)=S5Packet.scale (conj (c 2)) Q:=by
 have H:((lift (adjointRows (weightedRows (N:=N) c))):Joint N→ₐ[ℂ]Col N).comp (multiSpread (N:=N) triB)=S5Packet.scale (conj (c 2)):=by
  apply MvPolynomial.algHom_ext;intro e
  rw [AlgHom.comp_apply,multiSpread_X,map_sum]
  simp_rw [weighted_adjoint_coordinate]
  simp [triA,triB,S5Packet.scale]
 exact congrArg (fun f:Col N→ₐ[ℂ]Col N=>f Q) H

lemma scaled_B(c:Fin 3→ℂ)(es:List (Edge N)):
 scaleSlots c (slotBMonomial es)=C (c 1^es.length)*slotBMonomial es:=by
 induction es with
 | nil=>simp [slotBMonomial]
 | cons e es IH=>
   rw [slotBMonomial,map_mul,slotTag_X,show scaleSlots c (X (1,e))=C (c 1)*X (1,e) by simp [scaleSlots],IH]
   simp only [List.length_cons,pow_succ,map_mul]
   ring

lemma derivative_hom(es:List (Edge N))(F:Col N)(d:ℕ)(HF:F.IsHomogeneous d):
 (seqDeriv es F).IsHomogeneous (d-es.length):=by
 induction es generalizing F d with
 | nil=>simpa [seqDeriv] using HF
 | cons e es IH=>
   unfold seqDeriv
   have H:=IH (pderiv e F) (d-1) HF.pderiv
   simpa only [List.length_cons] using (show (seqDeriv es (pderiv e F)).IsHomogeneous (d-(es.length+1)) by convert H using 1 <;>omega)

theorem actual_scaled_join(c:Fin 3→ℂ)(es:List (Edge N))(S F G:Col N)(s p:ℕ)(HS:S.IsHomogeneous s)(HF:F.IsHomogeneous p):
 Gaussian.inner (multiJoinLeft es S F) (scaleSlots c (multiJoinRight es G))=
 c 0^(s-es.length)*c 1^es.length*c 2^(p-es.length)*Gaussian.inner (multiJoinLeft es S F) (multiJoinRight es G):=by
 have HS':(seqDeriv (es.map swapEdge) S).IsHomogeneous (s-es.length):=by simpa only [List.length_map] using derivative_hom (es.map swapEdge) S s HS
 have HF':(seqDeriv es F).IsHomogeneous (p-es.length):=derivative_hom es F p HF
 conv_lhs=>rw [multiJoinRight,map_mul,scaled_B,scaledSpread,mul_assoc,inner_scalarR]
 conv_lhs=>rw [multiJoinLeft,transport_slotB_sequence,←inner_conj,measured_lift_adjoint,map_mul,adjoint_tag,adjoint_spread,S5Packet.scale_homogeneous _ _ HS',S5Packet.scale_homogeneous _ _ HF']
 have E:(C (conj (c 0)^(s-es.length))*seqDeriv (es.map swapEdge) S)*(C (conj (c 2)^(p-es.length))*seqDeriv es F)=
   C (conj (c 0)^(s-es.length)*conj (c 2)^(p-es.length))*(seqDeriv (es.map swapEdge) S*seqDeriv es F):=by rw [map_mul];ring
 rw [E,inner_scalarR]
 simp only [map_mul,map_pow,starRingEnd_self_apply,inner_conj]
 rw [actual_multiJoinPair];ring

#print axioms actual_scaled_join
end AdS5CFT4.Protected.ThreeEdgeAngular
