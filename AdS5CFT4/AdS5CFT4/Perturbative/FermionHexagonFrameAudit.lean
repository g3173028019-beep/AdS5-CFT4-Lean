import AdS5CFT4.Perturbative.FermionHexagonTwoOnShell

/-! Explicit frame convention audit for source 1607.02542 A.18--19.
For one excitation on each of the first two edges the paper's
string-to-spin multiplier is exp(i(q-p)/4), whereas our historical
fermionRawHex uses exp(iq/2), i.e. an external leg phase
exp(i(p+q)/4). The complete opposite-pair three-point observable,
including all six assignments and both diagonal measure pairs,
is invariant under exactly that rephasing. No source conflict. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Complex Real BES MagnonRep FermionPartition
open scoped ComplexConjugate

theorem paper_frame_multiplier(p q:ℝ):
    (phase (p/4)*phase (q/4)*phase (-q/2))⁻¹=
      phase (-(p+q)/4)*phase (q/2):=by
  rw [←phase_add,←phase_add,←phase_add,phase_inv_flip]
  congr 1
  ring

def legPhase(p:ℝ)(i:Fin 2):ℂ:=phase (-(pairMom p i)/4)
def rephased(f k:Fin 2→ℂ)(h:Fin 2→Fin 2→ℂ)(i j:Fin 2):ℂ:=f i*k j*h i j

theorem legPhase_pair(p:ℝ):legPhase p 0*legPhase p 1=1:=by
  unfold legPhase
  simp [pairMom]
  rw [←phase_add,show -p/4+p/4=0 by ring]
  simp [phase]

theorem full_rephased(h:Fin 2→Fin 2→ℂ)(f k:Fin 2→ℂ)(F:f 0*f 1=1)(K:k 0*k 1=1):
    full (rephased f k h)=full h:=by
  unfold full rephased
  rw [show (f 0*k 0*h 0 0)*(f 0*k 1*h 0 1)*(f 1*k 0*h 1 0)*(f 1*k 1*h 1 1)=
    (f 0*f 1)^2*(k 0*k 1)^2*(h 0 0*h 0 1*h 1 0*h 1 1) by ring,F,K]
  simp

theorem internal_rephased(h:Fin 2→Fin 2→ℂ)(f:Fin 2→ℂ)(F:f 0*f 1=1):
    rephased f f h 1 0=h 1 0:=by unfold rephased;rw [mul_comm (f 1),F,one_mul]

theorem six_rephase_invariant(a b f d:Fin 2→ℂ)(S T u v h k:Fin 2→Fin 2→ℂ)
    (F:f 0*f 1=1)(D:d 0*d 1=1):
    sixTerms a b S T (rephased f f u) (rephased d d v) (rephased f d h) (rephased d f k)=
      sixTerms a b S T u v h k:=by
  unfold sixTerms
  rw [full_rephased h f d F D,full_rephased k d f D F,
    internal_rephased u f F,internal_rephased v d D]
  have M(i j:Fin 2):
      rephased f d h i j*rephased d f k (1-j) (1-i)=h i j*k (1-j) (1-i):=by
    have X:f i*f (1-i)=1:=by fin_cases i <;> simp <;> first |exact F| simpa [mul_comm] using F
    have Y:d j*d (1-j)=1:=by fin_cases j <;> simp <;> first |exact D| simpa [mul_comm] using D
    unfold rephased
    rw [show (f i*d j*h i j)*(d (1-j)*f (1-i)*k (1-j) (1-i))=
      (f i*f (1-i))*(d j*d (1-j))*(h i j*k (1-j) (1-i)) by ring,X,Y]
    ring
  have M00:=M 0 0
  have M01:=M 0 1
  have M10:=M 1 0
  have M11:=M 1 1
  simp at M00 M01 M10 M11
  linear_combination -a 1*b 1*M00 - a 1*(b 0*T 0 1)*M01 -
    (a 0*S 0 1)*b 1*M10 - (a 0*S 0 1)*(b 0*T 0 1)*M11

def paperTwoB(g p q:ℝ)(l m:ℕ):ℂ:=
  partition (bridgeWave p l) (bridgeWave q m) (pairScatter g p) (pairScatter g q)
    (rephased (legPhase p) (legPhase p) (crossHex g p p))
    (rephased (legPhase q) (legPhase q) (crossHex g q q))
    (rephased (legPhase p) (legPhase q) (crossHex g p q))
    (rephased (legPhase q) (legPhase p) (crossHex g q p))

theorem actual_frame_partition_invariant(g p q:ℝ)(l m:ℕ):paperTwoB g p q l m=twoPhysicalB g p q l m:=by
  unfold paperTwoB twoPhysicalB
  rw [actual_six_partitions _ _ _ _ _ _ _ _ (wave_pair_unit p l) (wave_pair_unit q m),
      actual_six_partitions _ _ _ _ _ _ _ _ (wave_pair_unit p l) (wave_pair_unit q m),
      six_rephase_invariant _ _ _ _ _ _ _ _ _ _ (legPhase_pair p) (legPhase_pair q)]

def paperMeasure(g p:ℝ):ℂ:=phase (-p/2)*fermionMeasure g p
theorem paper_measure_pair_invariant(g p:ℝ):
    paperMeasure g p*paperMeasure g (-p)=fermionMeasure g p*fermionMeasure g (-p):=by
  unfold paperMeasure
  rw [show phase (-p/2)*fermionMeasure g p*(phase (- -p/2)*fermionMeasure g (-p))=
    (phase (-p/2)*phase (- -p/2))*(fermionMeasure g p*fermionMeasure g (-p)) by ring,←phase_add]
  rw [show -p/2+ - -p/2=0 by ring]
  simp [phase]

#print axioms paper_frame_multiplier
#print axioms actual_frame_partition_invariant
#print axioms paper_measure_pair_invariant
end AdS5CFT4.Perturbative.BetheFiniteG
