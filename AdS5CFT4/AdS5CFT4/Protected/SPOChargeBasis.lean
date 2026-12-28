import AdS5CFT4.Protected.ActualSPOMultiparticleBasis
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Finsupp.Basic

/-! Actual fixed-charge finite-dimensional multiparticle sector.
A homogeneous matrix polynomial has *only* the basis labels of
its physical weighted charge. This follows from applying the real
matrix homogeneous projection to the complete basis expansion,
not from an abstract Hilbert-series declaration. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset Module
open AdS5CFT4.Protected.TraceSplit (P)
open scoped Classical

def chargeFilter(r J:ℕ)(c:ParticleLabel r→₀ℂ):ParticleLabel r→₀ℂ:=
 c.filter (fun m=>particleCharge r m=J)

theorem actual_charge_projection(r J:ℕ)(c:ParticleLabel r→₀ℂ):
 homogeneousComponent J (multiPacket r c)=multiPacket r (chargeFilter r J c):=by
 rw [actual_packet_sum,actual_packet_sum,map_sum]
 have E(m:ParticleLabel r):homogeneousComponent J (C (c m)*multiSPO r m)=
    if particleCharge r m=J then C (c m)*multiSPO r m else 0:=by
  rw [homogeneousComponent_of_mem ((actual_multiparticle_charge r m).C_mul (c m))]
  by_cases h:particleCharge r m=J
  · simp only [if_pos h,if_pos h.symm]
  · simp only [if_neg h,if_neg (Ne.symm h)]
 simp_rw [E]
 unfold chargeFilter
 rw [Finsupp.support_filter,Finset.sum_filter]
 apply sum_congr rfl;intro m hm
 by_cases h:particleCharge r m=J
 · simp [h,Finsupp.filter_apply]
 · simp [h]

theorem actual_homogeneous_packet_support(r J:ℕ)(c:ParticleLabel r→₀ℂ)
 (H:(multiPacket r c).IsHomogeneous J):
 ∀m∈c.support,particleCharge r m=J:=by
 have E:=actual_charge_projection r J c
 rw [homogeneousComponent_eq_self H] at E
 have Q:=multi_packet_injective r E
 intro m hm
 by_contra h
 have X:=congrArg (fun c:ParticleLabel r→₀ℂ=>c m) Q
 change c m=(c.filter (fun m=>particleCharge r m=J)) m at X
 simp [Finsupp.filter_apply,h] at X
 exact (Finsupp.mem_support_iff.mp hm) X

abbrev ChargeLabel(r J:ℕ):= {m:ParticleLabel r // particleCharge r m=J}

lemma label_component_bound(r J:ℕ)(m:ChargeLabel r J)(i:Fin r):m.val i≤J:=by
 calc
  _≤(i.val+2)*m.val i:=Nat.le_mul_of_pos_left _ (by omega)
  _≤particleCharge r m.val:=by
    unfold particleCharge
    exact single_le_sum (f:=fun j:Fin r=>(j.val+2)*m.val j) (fun j _=>Nat.zero_le _) (mem_univ i)
  _=_:=m.property

def chargeLabelEmbedding(r J:ℕ):ChargeLabel r J ↪ (Fin r→Fin (J+1)) where
 toFun m i:=⟨m.val i,by have H:=label_component_bound r J m i;omega⟩
 inj':=by
  intro a b h
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun h i)

theorem finite_charge_labels(r J:ℕ):Finite (ChargeLabel r J):=
 Finite.of_injective _ (chargeLabelEmbedding r J).injective

def actualChargeSpace(r J:ℕ):Submodule ℂ (centeredInv (r+1)):=
 (homogeneousSubmodule (Fin (r+1)×Fin (r+1)) ℂ J).comap (centeredInv (r+1)).val.toLinearMap

def chargeState(r J:ℕ)(m:ChargeLabel r J):centeredInv (r+1):=actualSPOBasis r m.val

theorem charge_state_span(r J:ℕ):
 Submodule.span ℂ (Set.range (chargeState r J))=actualChargeSpace r J:=by
 apply le_antisymm
 · apply Submodule.span_le.mpr
   rintro x ⟨m,rfl⟩
   have H:=actual_multiparticle_charge r m.val
   rw [m.property] at H
   exact H
 · intro F hF
   let c:ParticleLabel r→₀ℂ:=(actualSPOBasis r).repr F
   have E:multiPacket r c=F.val:=by simp [multiPacket,c]
   have G:(multiPacket r c).IsHomogeneous J:=by
    rw [E];exact hF
   have S:=actual_homogeneous_packet_support r J c G
   have K:F=∑m∈c.support,c m • actualSPOBasis r m:=by
    have H:=(actualSPOBasis r).repr_symm_apply ((actualSPOBasis r).repr F)
    rw [LinearEquiv.symm_apply_apply,Finsupp.linearCombination_apply] at H
    exact H
   rw [K]
   apply Submodule.sum_mem
   intro m hm
   apply Submodule.smul_mem
   exact Submodule.subset_span ⟨⟨m,S m hm⟩,rfl⟩

lemma charge_state_independent(r J:ℕ):LinearIndependent ℂ (chargeState r J):=
 (actualSPOBasis r).linearIndependent.comp (fun m:ChargeLabel r J=>m.val) Subtype.val_injective

def actualChargeBasis(r J:ℕ):Basis (ChargeLabel r J) ℂ (actualChargeSpace r J):=
 (Basis.span (charge_state_independent r J)).map (LinearEquiv.ofEq _ _ (charge_state_span r J))

theorem actual_charge_dimension(r J:ℕ):
 Module.finrank ℂ (actualChargeSpace r J)=Nat.card (ChargeLabel r J):=by
 letI:Finite (ChargeLabel r J):=finite_charge_labels r J
 letI:Fintype (ChargeLabel r J):=Fintype.ofFinite _
 rw [Module.finrank_eq_card_basis (actualChargeBasis r J),Nat.card_eq_fintype_card]

#print axioms actual_charge_dimension
#print axioms actual_charge_projection
#print axioms actual_homogeneous_packet_support
#print axioms finite_charge_labels
end AdS5CFT4.Protected.SingleParticle
