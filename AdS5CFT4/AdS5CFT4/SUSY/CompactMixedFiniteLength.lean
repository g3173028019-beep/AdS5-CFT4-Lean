import AdS5CFT4.SUSY.CompactMixedOccProjection
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/-! The original infinite polynomial Fock has genuinely finite
total-length cuts: project each occupied bosonic packet, use the
measured positive fermion count, and obtain a uniform finite bound.
No trace-counting or polynomial-span dimension assumption. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def lengthCut(N l:ℕ):Submodule ℂ (Mix N):=
  LinearMap.ker (flavorLength N-(l:ℂ) • (1:Op N))
lemma lengthCut_mem{N l:ℕ}{v:Mix N}:
    v∈lengthCut N l↔flavorLength N v=(l:ℂ) • v:=by
  change (flavorLength N-(l:ℂ) • (1:Op N)) v=0↔_
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero]

def occBound(N l:ℕ):Set (Occ N):={t|∀p:Color N,t p≤l}

theorem actual_packet_occupation_bound{N l:ℕ}{v:Mix N}(h:v∈lengthCut N l)
    (t:Occ N)(ht:t∈v.support):occCount t≤l:=by
  have hlen:=lengthCut_mem.mp h
  let w:=occProject t v
  have hw:w≠0:=by
    unfold w
    rw [occProject_apply]
    simpa using Finsupp.mem_support_iff.mp ht
  have K:=LinearMap.congr_fun (length_project_comm t) v
  change occProject t (flavorLength N v)=flavorLength N w at K
  rw [hlen,map_smul] at K
  change (l:ℂ) • w=flavorLength N w at K
  have E:NB N w=(occCount t:ℂ) • w:=by
    unfold w
    rw [occProject_apply,NB_on_single]
  have H:NF N w=((l:ℂ)-(occCount t:ℂ)) • w:=by
    change (l:ℂ) • w=NB N w+NF N w at K
    rw [E] at K
    rw [sub_smul]
    exact eq_sub_of_add_eq ((add_comm _ _).trans K.symm)
  have P:=actual_NF_nonnegative w
  rw [H,gram_smul_left,star_sub,star_natCast,star_natCast,Complex.mul_re] at P
  simp at P
  have G:=gram_positive w hw
  have U:0≤(l:ℝ)-(occCount t:ℝ):=nonneg_of_mul_nonneg_left P G
  exact_mod_cast (sub_nonneg.mp U)

theorem actual_length_support_bound(N l:ℕ):
    lengthCut N l ≤ Finsupp.supported (F N) ℂ (occBound N l):=by
  intro v hv
  change (↑v.support : Set (Occ N)) ⊆ occBound N l
  intro t ht
  intro p
  exact (Finset.single_le_sum (fun q _=>Nat.zero_le (t q)) (Finset.mem_univ p)).trans
    (actual_packet_occupation_bound hv t ht)

lemma occBound_finite(N l:ℕ):Finite (occBound N l) :=by
  let f:(occBound N l)→(Color N→Fin (l+1)):=fun t p=>⟨t.1 p,Nat.lt_succ_of_le (t.2 p)⟩
  apply Finite.of_injective f
  intro t s h
  apply Subtype.ext
  ext p
  exact congrArg Fin.val (congrFun h p)

theorem actual_length_finite(N l:ℕ):FiniteDimensional ℂ (lengthCut N l):=by
  letI : Module.Finite ℂ (F N):=Module.Finite.of_basis (DerivativeFermion.ebasis 1 N)
  letI : Finite (occBound N l):=occBound_finite N l
  let E : (Finsupp.supported (F N) ℂ (occBound N l)) ≃ₗ[ℂ]
      ((occBound N l)→₀F N):=Finsupp.supportedEquivFinsupp (occBound N l)
  letI : FiniteDimensional ℂ (Finsupp.supported (F N) ℂ (occBound N l)):=
    FiniteDimensional.of_injective E.toLinearMap E.injective
  exact Submodule.finiteDimensional_of_le (actual_length_support_bound N l)

#print axioms actual_packet_occupation_bound
#print axioms actual_length_support_bound
#print axioms actual_length_finite
end AdS5CFT4.SUSY.CompactMixed
