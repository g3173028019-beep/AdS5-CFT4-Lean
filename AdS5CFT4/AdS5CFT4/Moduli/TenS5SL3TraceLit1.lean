import AdS5CFT4.Moduli.TenS5SL3GaugeTraceRep
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
theorem actual_SL3_trace6(P Q:Mat3):traceRead P Q 6=rawSectorGaugeTrace P Q 6:=by sl3_trace_reduce
theorem actual_SL3_trace7(P Q:Mat3):traceRead P Q 7=rawSectorGaugeTrace P Q 7:=by sl3_trace_reduce
theorem actual_SL3_trace8(P Q:Mat3):traceRead P Q 8=rawSectorGaugeTrace P Q 8:=by sl3_trace_reduce
theorem actual_SL3_trace9(P Q:Mat3):traceRead P Q 9=rawSectorGaugeTrace P Q 9:=by sl3_trace_reduce
theorem actual_SL3_trace10(P Q:Mat3):traceRead P Q 10=rawSectorGaugeTrace P Q 10:=by sl3_trace_reduce
#print axioms actual_SL3_trace6
#print axioms actual_SL3_trace7
#print axioms actual_SL3_trace8
#print axioms actual_SL3_trace9
#print axioms actual_SL3_trace10
end AdS5CFT4.Moduli.ChiralSL3
