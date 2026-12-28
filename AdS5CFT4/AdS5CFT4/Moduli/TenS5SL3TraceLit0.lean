import AdS5CFT4.Moduli.TenS5SL3GaugeTraceRep
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
theorem actual_SL3_trace1(P Q:Mat3):traceRead P Q 1=rawSectorGaugeTrace P Q 1:=by sl3_trace_reduce
theorem actual_SL3_trace3(P Q:Mat3):traceRead P Q 3=rawSectorGaugeTrace P Q 3:=by sl3_trace_reduce
theorem actual_SL3_trace4(P Q:Mat3):traceRead P Q 4=rawSectorGaugeTrace P Q 4:=by sl3_trace_reduce
theorem actual_SL3_trace5(P Q:Mat3):traceRead P Q 5=rawSectorGaugeTrace P Q 5:=by sl3_trace_reduce
#print axioms actual_SL3_trace1
#print axioms actual_SL3_trace3
#print axioms actual_SL3_trace4
#print axioms actual_SL3_trace5
end AdS5CFT4.Moduli.ChiralSL3
