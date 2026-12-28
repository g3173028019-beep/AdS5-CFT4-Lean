import AdS5CFT4.SUSY.CompactMixedOddTraceCharge
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
/-! Real fermion parity is the Clifford/exterior involution in
each original Bargmann coefficient, not an imposed sign on
possibly overcomplete traces. It fixes scalar creators/annihilators
and anticommutes with both genuine odd operations. -/
noncomputable section
open BigOperators
open AdS5CFT4.SUSY.DerivativeFermion
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def extParity(N:ℕ):F N→ₐ[ℂ]F N:=CliffordAlgebra.involute
lemma extParity_basis{N:ℕ}(s:Finset (DerivativeFermion.Ix 1 N)):
    extParity N (DerivativeFermion.ebasis 1 N s)=
      (-1:ℂ)^s.card • DerivativeFermion.ebasis 1 N s:=by
  rw [DerivativeFermion.ebasis,ExteriorAlgebra.basis_apply]
  let v:Fin s.card→DerivativeFermion.Vec 1 N:=
    DerivativeFermion.vbasis 1 N ∘ Set.powersetCard.ofFinEmbEquiv.symm (⟨s,rfl⟩:Set.powersetCard _ s.card)
  change CliffordAlgebra.involute (ExteriorAlgebra.ιMulti ℂ s.card v)=(-1:ℂ)^s.card • ExteriorAlgebra.ιMulti ℂ s.card v
  rw [ExteriorAlgebra.ιMulti_apply,List.ofFn_comp',CliffordAlgebra.involute_prod_map_ι,List.length_ofFn]

lemma extParity_A{N:ℕ}(p:Color N)(w:F N):
    extParity N (DerivativeFermion.A (mode p) w)=
      -DerivativeFermion.A (mode p) (extParity N w):=by
  have E:(extParity N).toLinearMap.comp (A (mode p))=
      -((A (mode p)).comp (extParity N).toLinearMap):=by
    apply (ebasis 1 N).ext
    intro s
    change extParity N (A (mode p) (ebasis 1 N s))= -(A (mode p) (extParity N (ebasis 1 N s)))
    let i:=ixEquiv 1 N (mode p)
    have H:(ixEquiv 1 N).symm i=mode p:=by simp [i]
    rw [←H]
    by_cases h:i∈s
    · rw [A_basis_present i s h,extParity_basis,map_smul,extParity_basis,map_smul,A_basis_present i s h]
      have L:s.card=(s.erase i).card+1:=by
        have hc:0<s.card:=Finset.card_pos.mpr ⟨i,h⟩
        rw [Finset.card_erase_of_mem h];omega
      rw [L,pow_succ,smul_smul,smul_smul]
      rw [mul_neg_one,neg_mul,neg_smul,neg_neg,mul_comm]
    · rw [A_basis_absent i s h,map_zero,extParity_basis,map_smul,A_basis_absent i s h,smul_zero,neg_zero]
  exact LinearMap.congr_fun E w

def mixedParity(N:ℕ):Op N:=Finsupp.lsum ℂ (fun t=>(Finsupp.lsingle t).comp (extParity N).toLinearMap)
lemma mixedParity_single{N:ℕ}(t:Occ N)(w:F N):
    mixedParity N (Finsupp.single t w)=Finsupp.single t (extParity N w):=by
  rw [mixedParity,Finsupp.lsum_single];rfl
lemma mixedParity_sq(N:ℕ):mixedParity N*mixedParity N=1:=by
  apply Finsupp.lhom_ext;intro t w
  simp only [Module.End.mul_apply,mixedParity_single,extParity,CliffordAlgebra.involute_involute]
  rfl
lemma parity_BC{N:ℕ}(p:Color N):comm (mixedParity N) (BC p)=0:=by
  apply comm_zero.mpr
  apply Finsupp.lhom_ext;intro t w
  simp only [Module.End.mul_apply,mixedParity_single,BC_single]
lemma parity_BA{N:ℕ}(p:Color N):comm (mixedParity N) (BA p)=0:=by
  apply comm_zero.mpr
  apply Finsupp.lhom_ext;intro t w
  simp only [Module.End.mul_apply,mixedParity_single,BA_single,map_smul]
lemma parity_FC{N:ℕ}(p:Color N):anti (mixedParity N) (FC p)=0:=by
  apply Finsupp.lhom_ext;intro t w
  simp only [anti,LinearMap.add_apply,Module.End.mul_apply,mixedParity_single,FC_single,DerivativeFermion.C,
    LinearMap.mulLeft_apply,extParity,map_mul,DerivativeFermion.χ,CliffordAlgebra.involute_ι,neg_mul,Finsupp.single_neg,neg_add_cancel,
    LinearMap.zero_apply]
lemma parity_FA{N:ℕ}(p:Color N):anti (mixedParity N) (FA p)=0:=by
  apply Finsupp.lhom_ext;intro t w
  simp only [anti,LinearMap.add_apply,Module.End.mul_apply,mixedParity_single,FA_single,extParity_A,Finsupp.single_neg,
    neg_add_cancel,LinearMap.zero_apply]

theorem actual_parity_number_basis{N:ℕ}(t:Occ N)(s:Finset (DerivativeFermion.Ix 1 N)):
    mixedParity N (Finsupp.single t (DerivativeFermion.ebasis 1 N s))=
      (-1:ℂ)^s.card • Finsupp.single t (DerivativeFermion.ebasis 1 N s):=by
  rw [mixedParity_single,extParity_basis,Finsupp.smul_single]

#print axioms mixedParity_sq
#print axioms parity_FA
#print axioms actual_parity_number_basis
end AdS5CFT4.SUSY.CompactMixed
