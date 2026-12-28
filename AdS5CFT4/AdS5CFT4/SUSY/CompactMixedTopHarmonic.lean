import AdS5CFT4.SUSY.CompactMixedCartanVandermonde
import AdS5CFT4.SUSY.CompactMixedHarmonicRep
/-! Actual all-rank nonzero one-loop protected class with N−1 odd
trace factors. The auxiliary trace-center exterior direction appears
only on the marker side, never in the physical Fock source. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def topIndices(n:ℕ):List ℕ:=List.ofFn fun i:Fin n=>i.val+1
def topTraceSource(n:ℕ):Mix (n+1):=traceOddList (n+1) (topIndices n)
def distinctDiag(N:ℕ)(i:Fin N):ℂ:=i.val
lemma distinctDiag_inj(N:ℕ):Function.Injective (distinctDiag N):=by
  intro i j E
  unfold distinctDiag at E
  exact Fin.ext (by exact_mod_cast E)

lemma oddReadProduct_map{N:ℕ}(d:Fin N→ℂ)(l:List ℕ):
    oddReadProduct d l=(l.map (fullOddTraceRead d)).prod:=by
  induction l with
  | nil=>rfl
  | cons k l ih=>simp only [oddReadProduct,List.map_cons,List.prod_cons,ih]

theorem augmented_top_marker(n:ℕ)(d:Fin (n+1)→ℂ):
    ExteriorAlgebra.ι ℂ (fun _=>1) * fullCartanMark d (topTraceSource n)=
      ExteriorAlgebra.ιMulti ℂ (n+1) (augPower d):=by
  rw [topTraceSource,actual_full_Cartan_read,oddReadProduct_map,topIndices,List.map_ofFn,
    ExteriorAlgebra.ιMulti_apply,List.ofFn_succ,List.prod_cons]
  congr 1

theorem actual_topTrace_not_relation(n:ℕ):topTraceSource n∉relationSpan (n+1):=by
  intro E
  have H:=actual_full_Cartan_annihilates (distinctDiag (n+1)) E
  have J:=augmented_top_marker n (distinctDiag (n+1))
  rw [H,mul_zero] at J
  exact actual_augmented_power_nonzero _ (distinctDiag_inj (n+1)) J.symm

theorem actual_topTrace_harmonic(n:ℕ):
    ∃q:physicalCut (n+1) (oddListLength (topIndices n)),
      q≠0∧physicalH (n+1) (oddListLength (topIndices n)) q=0∧
      topTraceSource n-(q:Mix (n+1))∈relationSpan (n+1):=by
  let v:physicalCut (n+1) (oddListLength (topIndices n)):=
    ⟨topTraceSource n,actual_traceOddList_physical (by omega) _⟩
  obtain ⟨q,hq,hr⟩:=actual_harmonic_rep (N:=n+1) (by omega) (oddListLength (topIndices n)) v
  have E:topTraceSource n-(q:Mix (n+1))∈relationSpan (n+1):=relationCut_mem.mp hr
  refine ⟨q,?_,hq,E⟩
  intro H
  rw [H] at E
  change topTraceSource n-0∈relationSpan (n+1) at E
  rw [sub_zero] at E
  exact actual_topTrace_not_relation n E

#print axioms augmented_top_marker
#print axioms actual_topTrace_not_relation
#print axioms actual_topTrace_harmonic
end AdS5CFT4.SUSY.CompactMixed
