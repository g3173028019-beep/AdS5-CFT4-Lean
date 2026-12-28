import AdS5CFT4.Moduli.TenS5SL3GaugeMonomial
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
def rawSectorGaugeTrace(P Q:Mat3)(g:Pair15):ℝ:=
 if mixed g then 4*(P 0 0+Q 0 0)+2*(P 1 1*P 2 2+Q 1 1*Q 2 2)-(P 1 2)^2-(P 2 1)^2-(Q 1 2)^2-(Q 2 1)^2
 else if aOf g<3 then 6+2*(P*Q).trace else 6+2*(Q*P).trace
macro "sl3_trace_reduce" : tactic => `(tactic| norm_num [traceRead,traceAtom,nweight,npartner,bs,basisSign,oldLabel,newLabel,lowAxis,highAxis,subAxis,gaugeOf,activeT,passiveT,complementPair,xSignV,missLow,missHigh,mixed,jPartner,jSign,jSignV,switch,aOf,bOf,encPair,blockMat,atHalf,rawSectorGaugeTrace,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ] <;>ring)
/-- Literal representative traces in true signed basis, arbitrary
actual 3×3 entries, even before symmetry. -/
theorem actual_SL3_repI(P Q:Mat3):traceRead P Q 0=rawSectorGaugeTrace P Q 0:=by sl3_trace_reduce
theorem actual_SL3_repJ(P Q:Mat3):traceRead P Q 12=rawSectorGaugeTrace P Q 12:=by sl3_trace_reduce
theorem actual_SL3_repMix(P Q:Mat3):traceRead P Q 2=rawSectorGaugeTrace P Q 2:=by sl3_trace_reduce
#print axioms actual_SL3_repI
#print axioms actual_SL3_repJ
#print axioms actual_SL3_repMix
end AdS5CFT4.Moduli.ChiralSL3
