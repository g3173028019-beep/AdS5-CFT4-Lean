import AdS5CFT4.Moduli.TenS5SL3GaugeTraceRep
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
theorem actual_SL3_trace11(P Q:Mat3):traceRead P Q 11=rawSectorGaugeTrace P Q 11:=by sl3_trace_reduce
theorem actual_SL3_trace13(P Q:Mat3):traceRead P Q 13=rawSectorGaugeTrace P Q 13:=by sl3_trace_reduce
theorem actual_SL3_trace14(P Q:Mat3):traceRead P Q 14=rawSectorGaugeTrace P Q 14:=by sl3_trace_reduce
#print axioms actual_SL3_trace11
#print axioms actual_SL3_trace13
#print axioms actual_SL3_trace14
end AdS5CFT4.Moduli.ChiralSL3
