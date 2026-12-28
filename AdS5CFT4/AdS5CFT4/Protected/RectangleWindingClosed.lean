import AdS5CFT4.Protected.RectangleWindingNorm
/-! Exact finite-rank contour-edge winding sum. The rectangular
background looks like vacuum rank N+K for every positive q≤N,
but at q>N and K>0 the true filled-sea cutoff excludes a strict
positive spectral contribution. No large-N approximation. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangleWinding
open Finset Complex
open scoped Classical
def edgeWeight(M q j:ℕ):ℂ:=rising (M-1-j) q

theorem exact_rectangular_winding(N K q:ℕ)(hq:0<q):
 measuredPair N K q=∑j∈range (min N q),edgeWeight (N+K) q j:=by
 rw [actual_winding_HHLL N K q hq]
 rw [←Equiv.sum_comp Fin.revPerm (fun i:Fin N=>if allowed q i then rising (K+i.val) q else 0)]
 have R(i:Fin N): ((Fin.revPerm i).val)=N-1-i.val:=by
   change N-(i.val+1)=_; omega
 have V(i:Fin N):allowed q (Fin.revPerm i)↔i.val<q:=by
   unfold allowed;rw [R];omega
 have E(i:Fin N):K+(Fin.revPerm i).val=N+K-1-i.val:=by rw [R];omega
 simp_rw [V,E]
 change (∑i:Fin N,if i.val<q then edgeWeight (N+K) q i.val else 0)=_
 rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>if i<q then edgeWeight (N+K) q i else 0),←sum_filter]
 congr 1
 ext j
 simp only [mem_filter,mem_range];omega

theorem effective_vacuum_rank(N K q:ℕ)(hq:0<q)(H:q≤N):
 measuredPair N K q=measuredPair (N+K) 0 q:=by
 rw [exact_rectangular_winding N K q hq,exact_rectangular_winding (N+K) 0 q hq]
 simp [Nat.min_eq_right H,Nat.min_eq_right (show q≤N+K by omega)]

def edgeWeightReal(M q j:ℕ):ℝ:=(((M-1-j+q).factorial):ℝ)/(M-1-j).factorial
lemma edge_real_pos(M q j:ℕ):0<edgeWeightReal M q j:=by unfold edgeWeightReal;positivity
lemma edge_cast(M q j:ℕ):edgeWeight M q j=(edgeWeightReal M q j:ℂ):=by
 simp [edgeWeight,edgeWeightReal,rising]
theorem normalized_real_weight(N K q:ℕ)(hq:0<q):
 measuredPair N K q=(↑(∑j∈range (min N q),edgeWeightReal (N+K) q j):ℂ):=by
 rw [exact_rectangular_winding N K q hq]
 simp_rw [edge_cast,Complex.ofReal_sum]
theorem strict_missing_winding(N K q:ℕ)(hK:0<K)(hq:N<q):
 (measuredPair N K q).re < (measuredPair (N+K) 0 q).re:=by
 have hq0:0<q:=by omega
 rw [normalized_real_weight N K q hq0,normalized_real_weight (N+K) 0 q hq0]
 simp only [Complex.ofReal_re,add_zero,Nat.min_eq_left hq.le]
 have A:N<min (N+K) q:=by omega
 have S:range N⊆range (min (N+K) q):=by intro j H; simp only [mem_range] at H ⊢;omega
 apply sum_lt_sum_of_subset S (i:=N) (by simp [A]) (by simp) (edge_real_pos _ _ _)
 intro j _ _
 exact (edge_real_pos _ _ _).le

#print axioms exact_rectangular_winding
#print axioms effective_vacuum_rank
#print axioms strict_missing_winding
end AdS5CFT4.Protected.RectangleWinding
