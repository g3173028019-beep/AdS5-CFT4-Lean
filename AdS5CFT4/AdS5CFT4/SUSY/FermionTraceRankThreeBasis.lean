import AdS5CFT4.SUSY.FermionTraceRankThreeSpectrum
import AdS5CFT4.SUSY.FermionicTraceCapacity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! Exact saturation of the finite-color exterior trace-algebra
capacity at SU(3). The basis is the actual measured four words,
not a conjectural stable trace list. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace FermionicTraceRank
set_option backward.isDefEq.respectTransparency false

lemma rank3State_mem(i:Fin 4):rank3State i∈traceAlg 3:=by
  have E:(traceWord 3 3)∈traceAlg 3:=by
    have E:=oddWord_mem 3 (0:Fin (3-1))
    simpa [FermionicTraceRank.oddWord] using E
  have J:(traceWord 3 5)∈traceAlg 3:=by
    have E:=oddWord_mem 3 (1:Fin (3-1))
    simpa [FermionicTraceRank.oddWord] using E
  fin_cases i <;>simp [rank3State,E,J,Subalgebra.mul_mem _ E J]

def rank3SubState(i:Fin 4):traceAlg 3:=⟨rank3State i,rank3State_mem i⟩
lemma rank3SubState_independent:LinearIndependent ℂ rank3SubState:=by
  apply ((traceAlg 3).val.toLinearMap.linearIndependent_iff_of_injOn
    Subtype.val_injective.injOn).mp
  exact rank3_physical_independent

instance rank3_traceFinite : Module.Finite ℂ (traceAlg 3) := by
  rw [←actual_range 3 (by decide)]
  letI : Module.Finite ℂ (ExteriorAlgebra ℂ (Fin (3-1)→ℂ)) :=
    Module.Finite.of_basis ((Pi.basisFun ℂ (Fin (3-1))).ExteriorAlgebra)
  exact Module.Finite.of_surjective (actualExterior 3).rangeRestrict.toLinearMap (actualExterior 3).rangeRestrict_surjective

theorem actual_rank3_trace_dimension:Module.finrank ℂ (traceAlg 3)=4:=by
  have E:=trace_capacity 3 (by decide)
  norm_num at E
  have H:=rank3SubState_independent.fintype_card_le_finrank
  norm_num at H
  omega

def rank3TraceBasis:Module.Basis (Fin 4) ℂ (traceAlg 3):=
  basisOfLinearIndependentOfCardEqFinrank rank3SubState_independent (by
    rw [actual_rank3_trace_dimension];rfl)

theorem rank3_basis_read(i:Fin 4):(rank3TraceBasis i:Fock 3)=rank3State i:=by
  have E:=congrFun (coe_basisOfLinearIndependentOfCardEqFinrank rank3SubState_independent
      (by rw [actual_rank3_trace_dimension];rfl)) i
  exact congrArg Subtype.val E

theorem actual_rank3_complete_trace_spectrum(i:Fin 4):
    H 3 (rank3TraceBasis i:Fock 3)=rank3Energy i • (rank3TraceBasis i:Fock 3):=by
  rw [rank3_basis_read,rank3_actual_energy]

#print axioms actual_rank3_trace_dimension
#print axioms actual_rank3_complete_trace_spectrum
end AdS5CFT4.SUSY.FermionD2
