import AdS5CFT4.SUSY.FullMixedOpenWick
import AdS5CFT4.SUSY.FullMixedWickTraceCorrelator

/-! Exact finite-rank free mode OPE operator for arbitrary
normal-ordered trace insertions. Unlike the vacuum Wick
sum this retains all open legs and acts on arbitrary
physical mixed Fock states; the previously checked
interaction, trace quotient and Gram share that space. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def openColorOPE {K L N:ℕ}(V:Mix K L N):ℕ→List (WickTraceInsertion K L)→
    List (WickToken K L N)→Mix K L N
  | _,[],w=>((openHistories w).map (openValue V)).sum
  | t,b::bs,w=>∑u:WickChoice N b,traceTermWeight t b u •
      openColorOPE V (t+1) bs (w++normalTokens (traceRawTokens t b u))

theorem actual_open_color_OPE {K L N:ℕ}(hN:0<N)(V:Mix K L N)
    (bs:List (WickTraceInsertion K L))(t:ℕ)(w:List (WickToken K L N)):
    wickWord w (traceProduct t bs V)=openColorOPE V t bs w:=by
  induction bs generalizing t w with
  | nil=>rw [traceProduct,Module.End.one_apply,actual_open_Wick hN,openColorOPE]
  | cons b bs IH=>
    rw [traceProduct,Module.End.mul_apply,traceWickInsertion,openColorOPE]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
    apply sum_congr rfl
    intro u _
    rw [←Module.End.mul_apply,←wickWord_append,IH (t+1)]

theorem finite_color_open_trace_OPE {K L N:ℕ}(hN:0<N)(V:Mix K L N)
    (bs:List (WickTraceInsertion K L)):
    traceProduct 0 bs V=openColorOPE V 0 bs []:=by
  simpa [wickWord] using actual_open_color_OPE hN V bs 0 []

#print axioms actual_open_color_OPE
#print axioms finite_color_open_trace_OPE
end AdS5CFT4.SUSY.FullMixed
