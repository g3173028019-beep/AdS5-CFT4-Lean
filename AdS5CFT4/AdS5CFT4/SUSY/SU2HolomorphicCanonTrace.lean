import AdS5CFT4.SUSY.SU2HolomorphicTraceNormalTable

/-! Trace of the eight literal ordered color matrices,
using the independently verified two- and three-letter
Pauli trace identities. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open Matrix MvPolynomial
open scoped Matrix

def traceCanon(k:Fin 8):Three:=![2,0,0,0,2*gramSix 1,2*gramSix 2,2*gramSix 4,
  C (2*Complex.I)*determinantState] k

theorem actual_trace_canon(k:Fin 8):(canonMat k).trace=traceCanon k:=by
  fin_cases k <;>simp [canonMat,traceCanon,Matrix.trace_one,actual_trace_single,
    actual_trace_pair,←mul_assoc,actual_trace_triple,gramSix]

#print axioms actual_trace_canon
end AdS5CFT4.SUSY.SU2Holomorphic
