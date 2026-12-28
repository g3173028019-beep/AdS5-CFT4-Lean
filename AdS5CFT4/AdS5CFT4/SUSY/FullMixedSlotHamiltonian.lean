import AdS5CFT4.SUSY.FullMixedPositionCut
import AdS5CFT4.SUSY.FullMixedWordHamiltonian
/-! The actual input delta contractions eliminate all input
packet sums: the one-loop normal-order vertex acts by choosing
two distinct ordered slots, reading their actual letter modes
and prefix CAR phase, and using the literal four output color
routings. This remains on original mixed Fock, not formal
independent trace basis vectors. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def pairPacket {K L N : ℕ} (p q : MMode K L N) : Packet K L N :=
    ((p.1,q.1),(p.2,q.2))

lemma packet_iff {K L N : ℕ} (v : Packet K L N) (p q : MMode K L N) :
    v=pairPacket p q ↔ first v=p ∧ second v=q := by
  rcases v with ⟨⟨a,b⟩,r,s⟩
  rcases p with ⟨c,p⟩
  rcases q with ⟨e,q⟩
  simp [pairPacket,first,second,Prod.mk.injEq,and_assoc,and_comm,and_left_comm]

def hitPacket {K L N : ℕ} (w : Word K L N) (i : Fin w.length)
    (j : Fin (w.eraseIdx i.val).length) : Packet K L N :=
  pairPacket (w.get i) ((w.eraseIdx i.val).get j)

def slotPhase {K L N : ℕ} (w : Word K L N) (i : Fin w.length)
    (j : Fin (w.eraseIdx i.val).length) : ℂ :=
  prefixSign (w.get i).1 w i.val *
    prefixSign ((w.eraseIdx i.val).get j).1 (w.eraseIdx i.val) j.val

def hitWeight {K L N : ℕ} (v : Packet K L N) (w : Word K L N)
    (i : Fin w.length) (j : Fin (w.eraseIdx i.val).length) : ℂ :=
    prefixSign (first v).1 w i.val * δ (first v) (w.get i) *
      (prefixSign (second v).1 (w.eraseIdx i.val) j.val * δ (second v) ((w.eraseIdx i.val).get j))

lemma hitWeight_read {K L N : ℕ} (v : Packet K L N) (w : Word K L N)
    (i : Fin w.length) (j : Fin (w.eraseIdx i.val).length) :
    hitWeight v w i j=if v=hitPacket w i j then slotPhase w i j else 0 := by
  simp only [hitPacket,packet_iff]
  by_cases A:first v=w[i.val] <;> by_cases B:second v=(w.eraseIdx i.val)[j.val] <;>
    simp [A,B,hitWeight,δ,slotPhase]

private lemma sum_dep_reorder {U V I W : Type*} [Fintype U] [Fintype V] [Fintype I]
    [AddCommMonoid W] {J : I→Type*} [∀ i,Fintype (J i)]
    (f : U→V→(i:I)→J i→W) :
    (∑ u,∑ v,∑ i,∑ j,f u v i j) = ∑ i,∑ j,∑ u,∑ v,f u v i j := by
  calc
    _=∑ u,∑ i,∑ v,∑ j,f u v i j:=by
      apply sum_congr rfl
      intro u _
      exact sum_comm
    _=∑ i,∑ u,∑ v,∑ j,f u v i j:=sum_comm
    _=∑ i,∑ u,∑ j,∑ v,f u v i j:=by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro u _
      exact sum_comm
    _=_:=by
      apply sum_congr rfl
      intro i _
      exact sum_comm

theorem actual_H_slot_packet {K L N : ℕ} (h : LPair K L→LPair K L→ℂ) (w : Word K L N) :
  H h (wordState w)=
    ∑i:Fin w.length,∑j:Fin (w.eraseIdx i.val).length,
      ∑u:Packet K L N,(coefficient h u (hitPacket w i j)*slotPhase w i j) •
      pairCreate u (wordState ((w.eraseIdx i.val).eraseIdx j.val)) := by
  calc
    _=∑u:Packet K L N,∑v:Packet K L N,∑i:Fin w.length,∑j:Fin (w.eraseIdx i.val).length,
      (coefficient h u v * hitWeight v w i j) • pairCreate u
       (wordState ((w.eraseIdx i.val).eraseIdx j.val)) := by
      unfold H ordered pairRemove
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,actual_double_positions,
        map_sum,map_smul,smul_sum,smul_smul,hitWeight]
    _=∑i:Fin w.length,∑j:Fin (w.eraseIdx i.val).length,∑u:Packet K L N,∑v:Packet K L N,
      (coefficient h u v * hitWeight v w i j) • pairCreate u
       (wordState ((w.eraseIdx i.val).eraseIdx j.val)) := by
      exact sum_dep_reorder _
    _=_:=by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro u _
      rw [sum_eq_single (hitPacket w i j)]
      · simp [hitWeight_read]
      · intro v _ hv
        simp [hitWeight_read,hv]
      · simp

theorem actual_H_slot_sew {K L N : ℕ} (h : LPair K L→LPair K L→ℂ) (w : Word K L N) :
  H h (wordState w)=
    ∑i:Fin w.length,∑j:Fin (w.eraseIdx i.val).length,∑u:LPair K L,
      ((-1/(2*(N:ℂ)))*h u (hitPacket w i j).1*slotPhase w i j) •
      sewCreate u (hitPacket w i j).2.1 (hitPacket w i j).2.2
        (wordState ((w.eraseIdx i.val).eraseIdx j.val)) := by
  rw [actual_H_slot_packet]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type]
  simp only [coefficient,sewCreate,smul_sum,LinearMap.sum_apply,LinearMap.smul_apply,smul_smul]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  simp only [pairCreate,first,second,Module.End.mul_apply]
  congr 1
  ring

#print axioms actual_H_slot_packet
#print axioms actual_H_slot_sew
end AdS5CFT4.SUSY.FullMixed
