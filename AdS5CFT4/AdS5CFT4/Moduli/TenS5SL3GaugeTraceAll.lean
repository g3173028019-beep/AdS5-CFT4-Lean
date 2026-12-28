import AdS5CFT4.Moduli.TenS5SL3TraceLit0
import AdS5CFT4.Moduli.TenS5SL3TraceLit1
import AdS5CFT4.Moduli.TenS5SL3TraceLit2
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open ChiralE6
def traceOK(P Q:Mat3)(g:Pair15):Prop:=traceRead P Q g=rawSectorGaugeTrace P Q g
lemma actual_trace_all_literal(P Q:Mat3)(g:Pair15):traceOK P Q g:=by
 fin_cases g
 · exact actual_SL3_repI P Q
 · exact actual_SL3_trace1 P Q
 · exact actual_SL3_repMix P Q
 · exact actual_SL3_trace3 P Q
 · exact actual_SL3_trace4 P Q
 · exact actual_SL3_trace5 P Q
 · exact actual_SL3_trace6 P Q
 · exact actual_SL3_trace7 P Q
 · exact actual_SL3_trace8 P Q
 · exact actual_SL3_trace9 P Q
 · exact actual_SL3_trace10 P Q
 · exact actual_SL3_trace11 P Q
 · exact actual_SL3_repJ P Q
 · exact actual_SL3_trace13 P Q
 · exact actual_SL3_trace14 P Q
theorem actual_all_sectorGaugeTrace(P Q:Mat3)(g:Pair15):sectorGaugeTrace P Q g=rawSectorGaugeTrace P Q g:=by rw [actual_sector_gauge_trace_read];exact actual_trace_all_literal P Q g
#print axioms actual_all_sectorGaugeTrace
end AdS5CFT4.Moduli.ChiralSL3
