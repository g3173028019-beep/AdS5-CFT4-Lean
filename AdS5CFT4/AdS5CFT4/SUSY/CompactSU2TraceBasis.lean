import AdS5CFT4.SUSY.CompactSU2TraceComplete
import AdS5CFT4.SUSY.CompactSU2TraceCharges
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Final exact algebraic eigenbasis of the full
literal SU(2) compact mixed trace space. The actual
occupation charge separates every family label,
including degenerate H eigenvalues, so the complete
span is a genuine independent basis. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed

def basisFamily(p:Fin 4×ℕ):Mix 2:=physicalFamily p.1 p.2

theorem actual_charge_injective:Function.Injective (fun p:Fin 4×ℕ=>(charge p.1 p.2:ℂ)):=by
  rintro ⟨s,k⟩ ⟨t,l⟩ H
  change (charge s k:ℂ)=(charge t l:ℂ) at H
  have E:charge s k=charge t l:=by exact_mod_cast H
  fin_cases s <;>fin_cases t <;>norm_num [charge] at E ⊢ <;>omega

theorem actual_family_independent:LinearIndependent ℂ basisFamily:=by
  apply Module.End.eigenvectors_linearIndependent' occupation
    (fun p:Fin 4×ℕ=>(charge p.1 p.2:ℂ)) actual_charge_injective
  intro p
  exact ⟨Module.End.mem_eigenspace_iff.mpr (actual_family_charge p.1 p.2),actual_family_nonzero p.1 p.2⟩

theorem actual_full_trace_span:Submodule.span ℂ (Set.range basisFamily)=traceSpan:=by
  rw [actual_complete_traceSpectrum]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨s,k⟩,rfl⟩
    exact ⟨s,k,rfl⟩
  · rintro ⟨s,k,rfl⟩
    exact ⟨(s,k),rfl⟩

theorem actual_family_physical(s:Fin 4)(k:ℕ):
    (∀a b:Fin 2,G a b (physicalFamily s k)=0)∧
      ZB 2 (physicalFamily s k)=0∧ZF 2 (physicalFamily s k)=0:=by
  fin_cases s
  · exact actual_scalarTower_physical k
  · exact actual_oddProtected_physical k
  · exact physical_partner k
  · exact physical_tower k

theorem actual_ranktwo_mixed_trace_basis:
    LinearIndependent ℂ basisFamily ∧
    Submodule.span ℂ (Set.range basisFamily)=traceSpan ∧
    (∀p:Fin 4×ℕ,H 2 (basisFamily p)=energy p.1 p.2 • basisFamily p) ∧
    (∀p:Fin 4×ℕ,(∀a b:Fin 2,G a b (basisFamily p)=0)∧ZB 2 (basisFamily p)=0∧ZF 2 (basisFamily p)=0):=
  ⟨actual_family_independent,actual_full_trace_span,fun p=>actual_family_eigen p.1 p.2,
    fun p=>actual_family_physical p.1 p.2⟩

#print axioms actual_charge_injective
#print axioms actual_family_independent
#print axioms actual_ranktwo_mixed_trace_basis
end AdS5CFT4.SUSY.CompactMixed
