import AdS5CFT4.Protected.DoubleTraceCycles
import AdS5CFT4.Protected.ExtremalTraceWard

/-! # The independent planar double-trace metric in the Ward recursion
All Wick permutations are retained before taking N→∞ at fixed charge.
The two cyclic relabelings survive individually, including when the traces
are equal. A nonmatching ordered pair receives no disconnected planar Gram. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace
open Real Filter Finset TraceSplit
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace)
open scoped Topology Classical
def transport {m n:ℕ} (h:m=n) (s:TraceType m):TraceType n:=h▸s
lemma transport_type {m n:ℕ} (h:m=n) (s:TraceType m):(transport h s).cycleType=s.cycleType:=by subst n;rfl
lemma transport_trace {m n:ℕ} (h:m=n) (s:TraceType m) (N:ℕ):
 literalTrace (N:=N) (transport h s)=literalTrace s:=by subst n;rfl
lemma actual_pair (N q r:ℕ) (hq:0<q) (hr:0<r):
 group N q r=literalTrace (blocks q r):=by
 rw [group,literal_cycle N q hq,literal_cycle N r hr,blocks,AdS4CFT3.M2ActualProtectedDiagonalBlockProduct.literal_block_product]
lemma membership {n j:ℕ} (h:j∈cyclePart n):j=n:=by
 by_cases e:2≤n
 · simpa [cyclePart,e] using h
 · simp [cyclePart,e] at h
lemma distinguish {q r a b:ℕ} (hq:2≤q) (h:a+b=q+r) (ne:a≠q) (nr:a≠r):
 cyclePart q+cyclePart r≠cyclePart a+cyclePart b:=by
 intro eq
 have l:q∈cyclePart a+cyclePart b:=by rw [←eq];simp [cyclePart,hq]
 rcases Multiset.mem_add.mp l with u|u
 · exact ne (membership u).symm
 · have:=membership u;omega
def pairWeight (q r a:ℕ):ℕ:=(if a=q then q*r else 0)+(if a=r then q*r else 0)
lemma self_reads {q r:ℕ} (hq:2≤q) (hr:2≤r):
 Planar.leadingCount (blocks q r) (blocks q r)=pairWeight q r q:=by
 rw [Planar.leading_self,cycles_of_blocks];simp only [cyclePart,if_pos hq,if_pos hr]
 by_cases h:q=r
 · subst r;simp [pairWeight,Multiset.singleton_add];ring
 · simp [pairWeight,Multiset.singleton_add,h,Ne.symm h] <;> ring
lemma double_self {q r:ℕ} (hq:2≤q) (hr:2≤r):
 Tendsto (fun N=>four N q r q r/(N:ℂ)^(q+r)) atTop (𝓝 (pairWeight q r q:ℂ)):=by
 have h:=Planar.normalized_pair (blocks q r) (blocks q r)
 rw [self_reads hq hr] at h
 simpa [four,actual_pair _ _ _ (by omega:0<q) (by omega:0<r)] using h
theorem double_metric {q r a b:ℕ} (hq:2≤q) (hr:2≤r) (ha:0<a) (hb:0<b) (e:a+b=q+r):
 Tendsto (fun N=>four N q r a b/(N:ℂ)^(q+r)) atTop (𝓝 (pairWeight q r a:ℂ)):=by
 by_cases x:a=q
 · subst a;have:b=r:=by omega
   subst b;exact double_self hq hr
 by_cases y:a=r
 · subst a;have:b=q:=by omega
   subst b
   have h:=double_self hq hr
   have v:pairWeight q r r=pairWeight q r q:=by simp [pairWeight,x,Ne.symm x]
   rw [v];apply h.congr;intro N;unfold four group;rw [mul_comm (tr N r) (tr N q)]
 let t:=transport e (blocks a b)
 have ne:(blocks q r).cycleType≠t.cycleType:=by
   unfold t;rw [transport_type,cycles_of_blocks,cycles_of_blocks];exact distinguish hq e x y
 have h:=Planar.normalized_pair (blocks q r) t
 rw [Planar.leading_off_class _ _ ne] at h
 simp [pairWeight,x,y]
 apply h.congr;intro N
 rw [four,actual_pair N q r (by omega) (by omega),actual_pair N a b ha hb]
 rw [show t=transport e (blocks a b) by rfl,transport_trace]
end AdS5CFT4.Protected.ExtremeTrace
#print axioms AdS5CFT4.Protected.ExtremeTrace.double_metric
