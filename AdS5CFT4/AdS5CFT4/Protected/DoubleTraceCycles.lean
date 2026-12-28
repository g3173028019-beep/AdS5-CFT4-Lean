import AdS5CFT4.Protected.PlanarSingleCycle
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! # Disjoint color cycles for genuine double trace observables
A block of length one is really a fixed point. The embeddings below prove
the cycle type of the actual finSumFin-labelled trace permutation even when
the two lengths coincide, where the centralizer has an additional symmetry. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace
open Finset Equiv Equiv.Perm
open AdS4CFT3.M2AllRankTraceGram (TraceType blockEquiv blockTrace)
open scoped Classical
def left (q r:ℕ):Fin q↪Fin (q+r):=⟨fun i=>(blockEquiv q r) (Sum.inl i),(blockEquiv q r).injective.comp Sum.inl_injective⟩
def right (q r:ℕ):Fin r↪Fin (q+r):=⟨fun i=>(blockEquiv q r) (Sum.inr i),(blockEquiv q r).injective.comp Sum.inr_injective⟩
lemma different {q r:ℕ} (i:Fin q) (j:Fin r):left q r i≠right q r j:=by
 intro eq;have hh:Sum.inl i=Sum.inr j:=(blockEquiv q r).injective eq;contradiction
lemma all_left_or_right {q r:ℕ} (X:Fin (q+r)):
 (∃i:Fin q,X=left q r i) ∨ (∃j:Fin r,X=right q r j):=by
 obtain ⟨v,rfl⟩:∃v,(blockEquiv q r) v=X:=⟨(blockEquiv q r).symm X,by simp⟩
 cases v with | inl i=>exact Or.inl ⟨i,rfl⟩ | inr i=>exact Or.inr ⟨i,rfl⟩
lemma offL {q r:ℕ} (s:TraceType q) (i:Fin r):s.viaEmbedding (left q r) (right q r i)=right q r i:=by
 apply viaEmbedding_apply_of_notMem
 rintro ⟨j,hj⟩;exact different j i hj
lemma offR {q r:ℕ} (t:TraceType r) (i:Fin q):t.viaEmbedding (right q r) (left q r i)=left q r i:=by
 apply viaEmbedding_apply_of_notMem
 rintro ⟨j,hj⟩;exact different i j hj.symm
lemma block_split {q r:ℕ} (s:TraceType q) (t:TraceType r):
 blockTrace s t=s.viaEmbedding (left q r)*t.viaEmbedding (right q r):=by
 ext X
 rcases all_left_or_right X with ⟨i,rfl⟩|⟨j,rfl⟩
 · rw [mul_apply,offR,viaEmbedding_apply];simp [left,blockTrace]
 · rw [mul_apply,viaEmbedding_apply,offL];simp [right,blockTrace]
theorem block_type {q r:ℕ} (s:TraceType q) (t:TraceType r):
 (blockTrace s t).cycleType=s.cycleType+t.cycleType:=by
 have h:Equiv.Perm.Disjoint (s.viaEmbedding (left q r)) (t.viaEmbedding (right q r)):=by
   apply disjoint_iff_eq_or_eq.mpr;intro X
   rcases all_left_or_right X with ⟨i,rfl⟩|⟨j,rfl⟩
   · exact Or.inr (offR _ _)
   · exact Or.inl (offL _ _)
 rw [block_split,h.cycleType_mul];simp [viaEmbedding]
def cyclePart (n:ℕ):Multiset ℕ:=if 2≤n then {n} else 0
lemma each_type (n:ℕ):(finRotate n).cycleType=cyclePart n:=by
 by_cases h:2≤n
 · simpa [cyclePart,h] using cycleType_finRotate_of_le h
 · rw [cyclePart,if_neg h,cycleType_eq_zero]
   rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> exact Subsingleton.elim _ _
def blocks(q r:ℕ):TraceType (q+r):=blockTrace (finRotate q) (finRotate r)
theorem cycles_of_blocks(q r:ℕ):(blocks q r).cycleType=cyclePart q+cyclePart r:=by
 rw [blocks,block_type,each_type,each_type]
end AdS5CFT4.Protected.ExtremeTrace
#print axioms AdS5CFT4.Protected.ExtremeTrace.cycles_of_blocks
