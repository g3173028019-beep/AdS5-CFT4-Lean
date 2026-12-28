import AdS5CFT4.SUSY.FullMixedExtremalBlock
import AdS5CFT4.SUSY.FullMixedExtremalEvolution
import AdS5CFT4.SUSY.AllRankColorPhysicalSpan

/-! Complete actual source membership for the above extremal
radial matrix element. The daughter product is a physical
gauge singlet in the full finite-rank homogeneous quotient,
so the true measured eigenbasis covers it without an extra
spectral completeness assumption on the trace labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixedRadial
open FullMixed StableColor Finset
open scoped BigOperators Classical

lemma actual_trace_state_physical {K L N k:ℕ}(hk:2≤k)
    (a:Fin k→Label K L)(s:TracePerm k):
    suTraceState (N:=N) a s∈wordSpan K L N (k-2)∧
      ∀i j:Fin N,G i j (suTraceState (N:=N) a s)=0:=by
  obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le hk
  have Q:k=q+2:=by omega
  subst k
  revert a s
  rw [Q]
  intro a s
  rw [Nat.add_sub_cancel]
  apply (full_gauss_iff_trace _).mpr
  have E:suTraceState (N:=N) a s=suPermTrace a s:=by
    rw [actual_trace_creation]
    rfl
  rw [E]
  exact Submodule.subset_span ⟨(a,s),rfl⟩

theorem actual_product_physical {K L N m n:ℕ}(hk:2≤m+n)
    (b:Fin m→Label K L)(t:TracePerm m)(c:Fin n→Label K L)(r:TracePerm n):
    suTraceCreation (N:=N) b t (suTraceState c r)∈wordSpan K L N (m+n-2)∧
      ∀i j:Fin N,G i j (suTraceCreation (N:=N) b t (suTraceState c r))=0:=by
  rw [actual_trace_product_block]
  exact actual_trace_state_physical hk (Fin.append b c) (blockPerm t r)

/-- For every true all-rank physical source pair, an actual
finite spectral matrix element with explicit measured
coefficients exists, starts at the previously derived free
extremal three-point read, and its first log slope is the
literal full interaction H₂ (including BOTH crossed hits).
Here t is the stated weak leading-log scaling parameter. -/
theorem all_rank_extremal_transfer {K L N m n:ℕ}(hk:2≤m+n)
    (h:LPair K L→LPair K L→ℂ)(hh:spinHerm h)
    (a:Fin (m+n)→Label K L)(s:TracePerm (m+n))
    (b:Fin m→Label K L)(t:TracePerm m)(c:Fin n→Label K L)(r:TracePerm n):
    ∃ F:Fin (Module.finrank ℂ (TraceQuot K L N (m+n-2)))→Mix K L N,
      ∃ E:Fin (Module.finrank ℂ (TraceQuot K L N (m+n-2)))→ℝ,
      (∀i,F i∈wordSpan K L N (m+n-2)∧∀j k:Fin N,G j k (F i)=0)∧
      (∀i,H h (F i)=(E i:ℂ) • F i)∧
      transfer F E (suTraceState a s) (suTraceCreation b t (suTraceState c r)) 0=
        extremalColor (N:=N) a s b t c r ∧
      HasDerivAt (transfer F E (suTraceState a s) (suTraceCreation b t (suTraceState c r)))
        (-gram (suTraceState (N:=N) a s) (H h (suTraceCreation (N:=N) b t (suTraceState c r)))) 0:=by
  obtain ⟨F,E,P,O,D,A,V⟩:=full_physical_eigenbasis (N:=N) (m:=m+n-2) h hh
  let W:=suTraceCreation (N:=N) b t (suTraceState c r)
  have R:W=∑i,gram (F i) W • F i:=V W (actual_product_physical hk b t c r)
  refine ⟨F,E,P,D,?_,?_⟩
  · change gram (suTraceState (N:=N) a s) (evolution F E 0 W)=gram _ W
    rw [actual_zero F E W R]
  · exact actual_transfer_initial h F E D _ W R

#print axioms actual_product_physical
#print axioms all_rank_extremal_transfer
end AdS5CFT4.SUSY.FullMixedRadial
