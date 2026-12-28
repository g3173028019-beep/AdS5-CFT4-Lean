import AdS5CFT4.SUSY.FermionTraceCycleReadGeneric
/-! True rank-three eight-mode CAR readout of the product. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace
set_option backward.isDefEq.respectTransparency false
def rank3Probe:List (Color 3):=[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)]

def rank3Coeff:ℤ:=cycle35Coeff rank3Probe

theorem actual_rank3_trace_read:
    removalChain rank3Probe (traceWord 3 3*traceWord 3 5)=(rank3Coeff:ℂ) • (1:Fock 3):=
  actual_cycle35_read rank3Probe rfl

#print axioms actual_rank3_trace_read
end AdS5CFT4.SUSY.FermionD2
