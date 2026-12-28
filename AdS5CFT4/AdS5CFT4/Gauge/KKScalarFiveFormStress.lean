import AdS5CFT4.Gauge.KKScalarFiveFormHodge
import AdS5CFT4.Moduli.EqualRFluxStress
/-! Genuine diagonal ten-frame Einstein five-form source
F_{MPQRS}F_N{}^{PQRS}/96 from actual ordered exterior interiors.
For a fixed external index, two distinct five-form supports
have disjoint nonzero erased four-form slots, so cross terms
(including background) are not dropped by assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.IIB.RR
open AdS5CFT4.Moduli.EqualR (interior_generator eraseSlot erase_read slotAmp)
open Finset
open scoped BigOperators

def scalarSlotWeight(I:Sub 5)(i:IX):ℤ:=if i∈I.val then raising (eraseSlot I i) else 0

theorem scalar_insSign_sq(i:IX)(J:Sub 4):(insSign i J:ℝ)^2=1:=by
  have h:(insSign i J)^2=1:=by
    unfold insSign
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  exact_mod_cast h

theorem same_index_inner_slots(I J:Sub 5)(i:IX):
    inducedInner (AdS5CFT4.Moduli.IIB.RR.interior i (volumeGen I)) (AdS5CFT4.Moduli.IIB.RR.interior i (volumeGen J))=
      if I=J then (scalarSlotWeight I i:ℝ) else 0:=by
  unfold inducedInner
  simp_rw [interior_generator]
  by_cases hi:i∈I.val
  · by_cases hj:i∈J.val
    · by_cases e:I=J
      · subst J
        simp only [if_true]
        have h:=scalar_insSign_sq i (eraseSlot I i)
        simp [volumeGen,slotAmp,hi,scalarSlotWeight,mul_ite,ite_mul]
        linear_combination (raising (eraseSlot I i):ℝ)*h
      · have H:eraseSlot I i≠eraseSlot J i:=by
          intro h
          apply e
          apply Subtype.ext
          have HH:=congrArg Subtype.val h
          rw [erase_read I i hi,erase_read J i hj] at HH
          rw [←Finset.insert_erase hi,←Finset.insert_erase hj,HH]
        rw [if_neg e]
        apply Finset.sum_eq_zero
        intro k _
        by_cases K:k=eraseSlot I i
        · subst k;simp [volumeGen,H]
        · simp [volumeGen,K]
    · by_cases e:I=J
      · subst J
        exact (hj hi).elim
      · simp [slotAmp,hj,e]
  · by_cases e:I=J
    · subst J
      simp [slotAmp,scalarSlotWeight,hi]
    · simp [slotAmp,hi,e]

section Generic
variable {κ:Type*}[Fintype κ][DecidableEq κ]
def sparseScalarFive(S:κ→Sub 5)(c:κ→ℝ):Form 5:=fun I=>∑a:κ,c a*volumeGen (S a) I
def scalarRRdiag(F:Form 5)(i:IX):ℝ:=
    ((Fintype.card (Equiv.Perm (Fin 4))):ℝ)*inducedInner (AdS5CFT4.Moduli.IIB.RR.interior i F) (AdS5CFT4.Moduli.IIB.RR.interior i F)/96

theorem scalar_interior_sparse(S:κ→Sub 5)(c:κ→ℝ)(i:IX)(J:Sub 4):
    AdS5CFT4.Moduli.IIB.RR.interior i (sparseScalarFive S c) J=
      ∑a:κ,c a*AdS5CFT4.Moduli.IIB.RR.interior i (volumeGen (S a)) J:=by
  by_cases h:i∈J.val
  · simp [AdS5CFT4.Moduli.IIB.RR.interior,h]
  · let K:Sub 5:=⟨insert i J.val,by simp [J.property,h]⟩
    have E:AdS5CFT4.Moduli.IIB.RR.interior i (sparseScalarFive S c) J=(insSign i J:ℝ)*sparseScalarFive S c K:=by
      unfold AdS5CFT4.Moduli.IIB.RR.interior;rw [dif_neg h]
    have F(a:κ):AdS5CFT4.Moduli.IIB.RR.interior i (volumeGen (S a)) J=(insSign i J:ℝ)*volumeGen (S a) K:=by
      unfold AdS5CFT4.Moduli.IIB.RR.interior;rw [dif_neg h]
    rw [E]
    unfold sparseScalarFive
    rw [Finset.mul_sum]
    simp_rw [F]
    apply Finset.sum_congr rfl
    intro a _
    ring

theorem actual_sparse_diagonal_contraction(S:κ→Sub 5)(c:κ→ℝ)(i:IX):
    inducedInner (AdS5CFT4.Moduli.IIB.RR.interior i (sparseScalarFive S c)) (AdS5CFT4.Moduli.IIB.RR.interior i (sparseScalarFive S c))=
      ∑a:κ,∑b:κ,c a*c b*inducedInner (AdS5CFT4.Moduli.IIB.RR.interior i (volumeGen (S a))) (AdS5CFT4.Moduli.IIB.RR.interior i (volumeGen (S b))):=by
  unfold inducedInner
  simp_rw [scalar_interior_sparse]
  calc
    _=∑J:Sub 4,∑a:κ,∑b:κ,(raising J:ℝ)*
      (c a*AdS5CFT4.Moduli.IIB.RR.interior i (volumeGen (S a)) J)*(c b*AdS5CFT4.Moduli.IIB.RR.interior i (volumeGen (S b)) J):=by
        simp_rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro J _
        rw [Finset.sum_comm]
    _=∑a:κ,∑b:κ,∑J:Sub 4,(raising J:ℝ)*
      (c a*AdS5CFT4.Moduli.IIB.RR.interior i (volumeGen (S a)) J)*(c b*AdS5CFT4.Moduli.IIB.RR.interior i (volumeGen (S b)) J):=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
    _=_:=by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      ring

theorem actual_scalar_sparse_diag(S:κ→Sub 5)(hS:Function.Injective S)(c:κ→ℝ)(i:IX):
    scalarRRdiag (sparseScalarFive S c) i=(1/4)*(∑a:κ,(c a)^2*(scalarSlotWeight (S a) i:ℝ)):=by
  unfold scalarRRdiag
  rw [actual_sparse_diagonal_contraction]
  have E(a b:κ):S a=S b↔a=b:=hS.eq_iff
  simp_rw [same_index_inner_slots,E,mul_ite,mul_zero]
  simp [Fintype.card_perm,Finset.sum_ite_eq',pow_two]
  ring
end Generic
#print axioms same_index_inner_slots
#print axioms actual_scalar_sparse_diag
end AdS5CFT4.Gauge.KKNonAbelian
