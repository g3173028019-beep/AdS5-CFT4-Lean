import AdS5CFT4.SUSY.FullMixedWickTraceBlock

/-! Actual arbitrary non-extremal finite-color ordered trace
products. In the radial/free mode representation the
normal-ordered matrix insertions act on the SAME physical
vacuum Hilbert space. A genuine contraction can only go to
a strictly later inserted block; there are no self
contractions or U(N)-for-SU(N) replacements. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def traceProduct {K L N:ℕ}:ℕ→List (WickTraceInsertion K L)→Op K L N
  | _,[]=>1
  | t,b::bs=>traceWickInsertion t b*traceProduct (t+1) bs

lemma wickWord_append {K L N:ℕ}(u v:List (WickToken K L N)):
    wickWord (u++v)=wickWord u*wickWord v:=by
  induction u with
  | nil=>simp [wickWord]
  | cons x xs IH=>simp [wickWord,IH,mul_assoc]

def forbiddenFreeRead {K L N:ℕ}(H:WickHistory K L N):ℂ:=
  if H.pending=[] ∧ (∀q∈H.pairs,q.1<q.2) then H.coeff else 0

lemma admissible_vacuum_read {K L N:ℕ}(w:List (WickToken K L N))
    (hW:validOrder (·<·) w):
    ((wickHistories w).map vacuumRead).sum=((wickHistories w).map forbiddenFreeRead).sum:=by
  apply congrArg List.sum
  apply List.map_congr_left
  intro H hH
  have P:∀q∈H.pairs,q.1<q.2:=(history_invariants (·<·) w hW H hH).2.1
  unfold vacuumRead forbiddenFreeRead
  by_cases E:H.pending=[]
  · rw [if_pos E,if_pos (And.intro E P)]
  · rw [if_neg E,if_neg (fun h=>E h.1)]

def validPrefix {K L N:ℕ}(t:ℕ)(w:List (WickToken K L N)):Prop:=
  validOrder (·<·) w ∧ ∀x∈w,x.2.1<t

lemma extend_valid_prefix {K L N:ℕ}(t:ℕ)(w:List (WickToken K L N))
    (B:WickTraceInsertion K L)(u:WickChoice N B)(W:validPrefix t w):
    validPrefix (t+1) (w++normalTokens (traceRawTokens t B u)):=by
  refine ⟨?_,?_⟩
  · unfold validOrder
    rw [List.pairwise_append]
    refine ⟨W.1,normal_order_pairwise _,?_⟩
    intro x hx y hy X Y
    rw [trace_token_tag _ _ _ _ hy]
    exact W.2 x hx
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · have A:=W.2 x h
      omega
    · rw [trace_token_tag _ _ _ _ h];omega

/-- The actual history sum after expanding each independent
trace insertions' finite color indices and normal-order
orientations. Creation and annihilation weights include
the specified mode wavefunctions; no spacetime propagator
formula is presumed derived from their coefficients. -/
def fullColorContractions {K L N:ℕ}:ℕ→List (WickTraceInsertion K L)→
    List (WickToken K L N)→ℂ
  | _,[],w=>((wickHistories w).map forbiddenFreeRead).sum
  | t,b::bs,w=>∑u:WickChoice N b,traceTermWeight t b u *
      fullColorContractions (t+1) bs (w++normalTokens (traceRawTokens t b u))

theorem actual_full_color_contractions {K L N:ℕ}(hN:0<N)
    (bs:List (WickTraceInsertion K L))(t:ℕ)(w:List (WickToken K L N))
    (W:validPrefix t w):
    gram (vacuum K L N) (wickWord w (traceProduct t bs (vacuum K L N)))=
      fullColorContractions t bs w:=by
  induction bs generalizing t w with
  | nil=>
    rw [traceProduct,Module.End.one_apply,actual_vacuum_Wick hN,fullColorContractions,
      admissible_vacuum_read w W.1]
  | cons b bs IH=>
    rw [traceProduct,Module.End.mul_apply,traceWickInsertion,fullColorContractions]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,gram_sum_right,gram_smul_right]
    apply sum_congr rfl
    intro u _
    rw [←Module.End.mul_apply,←wickWord_append,IH (t+1) _
      (extend_valid_prefix t w b u W)]

theorem actual_ordered_trace_correlator {K L N:ℕ}(hN:0<N)
    (bs:List (WickTraceInsertion K L)):
    gram (vacuum K L N) (traceProduct 0 bs (vacuum K L N))=
      fullColorContractions (N:=N) 0 bs []:=by
  have V:validPrefix (K:=K) (L:=L) (N:=N) 0 []:=by simp [validPrefix,validOrder]
  simpa [wickWord] using actual_full_color_contractions hN bs 0 [] V

#print axioms extend_valid_prefix
#print axioms actual_full_color_contractions
#print axioms actual_ordered_trace_correlator
end AdS5CFT4.SUSY.FullMixed
