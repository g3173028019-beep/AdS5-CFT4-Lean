import AdS5CFT4.SUSY.SU2TraceSpectrumSource

/-! The lower harmonic representative is precisely the
previous independently verified rank-two protected state.
This identification follows from the actual finite-color
matrix source and faithful trace readout, not from an
abstract choice of an sl₂ vacuum. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.SU2Trace BMN
open Finset MvPolynomial
open scoped BigOperators

def harmonicRep (p q r:ℕ):P3:=formalState p q r (harmonic p q r)

lemma embedding_state(p q r:ℕ)(v:SU2Trace.coeff):
    traceEmbedding (formalState p q r v)=state p q r v:=by
  simp only [formalState,state,map_sum,map_mul,embedding_coeff,embedding_mono]

lemma harmonicRep_nonzero(p q r:ℕ):harmonicRep p q r≠0:=by
  obtain ⟨X,Z,hX,hZ,H⟩:=harmonic_nonzero p q r
  intro Q
  rw [state_eval,←harmonicRep,Q,map_zero] at H
  exact H rfl

theorem harmonicRep_lower(p q r:ℕ)(hr:r≤1):lowerOp (harmonicRep p q r)=0:=by
  apply (mul_eq_zero.mp (show discr*lowerOp (harmonicRep p q r)=0 from ?_)).resolve_left discr_nonzero
  apply no_trace_relation
  intro X Z hX hZ
  change evalRing X Z (physicalOp (harmonicRep p q r))=0
  rw [←rank_two_actual_D2 _ X Z hX hZ,harmonicRep,embedding_state]
  exact (harmonic_actual p q r hr).1 X Z hX hZ

lemma degree_sum {ι:Type*}(s:Finset ι)(f:ι→P3):degreeOp (∑i∈s,f i)=∑i∈s,degreeOp (f i):=by
  classical
  induction s using Finset.induction with
  | empty=>simp [degreeOp,dA,dB,dC]
  | insert i s H IH=>simp [H,degree_add,IH]

lemma formal_state_degree(p q r:ℕ)(v:SU2Trace.coeff):
    degreeOp (formalState p q r v)=((p+q+r:ℕ):P3)*formalState p q r v:=by
  unfold formalState
  rw [degree_sum,mul_sum]
  apply sum_congr rfl
  intro t ht
  have L:t≤min p q:=by have J:=mem_range.mp ht;omega
  have E:p-t+(r+2*t)+(q-t)=p+q+r:=by omega
  rw [degree_scale,degree_mono,E]
  ring

def towerState (p q r k:ℕ):P3:=discr^k*harmonicRep (p-k) (q-k) r

theorem towerState_nonzero(p q r k:ℕ):towerState p q r k≠0:=
  mul_ne_zero (pow_ne_zero _ discr_nonzero) (harmonicRep_nonzero _ _ _)

theorem towerState_eigen(p q r k:ℕ)(hr:r≤1)(hk:k≤min p q):
    physicalOp (towerState p q r k)=MvPolynomial.C (levelValue (p+q+r) k)*towerState p q r k:=by
  have E:(p-k)+(q-k)+r+2*k=p+q+r:=by omega
  unfold towerState
  rw [actual_radial_tower _ ((p-k)+(q-k)+r) (harmonicRep_lower _ _ _ hr)
    (formal_state_degree _ _ _ _) k,E]

theorem tower_actual_physical(p q r k:ℕ)(hr:r≤1)(hk:k≤min p q):
    (∀ X Z:M,X.trace=0→Z.trace=0→
      readAt X Z (oneLoop (traceEmbedding (towerState p q r k)))=
        levelValue (p+q+r) k*readAt X Z (traceEmbedding (towerState p q r k)))∧
    (∃ X Z:M,X.trace=0∧Z.trace=0∧readAt X Z (traceEmbedding (towerState p q r k))≠0):=by
  constructor
  · intro X Z hX hZ
    rw [rank_two_actual_D2 _ X Z hX hZ,towerState_eigen _ _ _ _ hr hk,map_mul,actual_embedding]
    simp [evalRing]
  · by_contra! H
    apply towerState_nonzero p q r k
    apply no_trace_relation
    intro X Z hX hZ
    rw [←actual_embedding]
    exact H X Z hX hZ

#print axioms harmonicRep_lower
#print axioms tower_actual_physical
end AdS5CFT4.SUSY.SU2TraceSpectrum
