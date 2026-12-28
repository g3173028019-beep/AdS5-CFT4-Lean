import AdS5CFT4.Localization.SymmetricOccupationDiagonal
/-! # Exact two-colour occupation moment of the original Symᵏ alphabet
The double finite layer count removes one or more indistinguishable
copies of each of two distinct colours. The actual triangular
convolution agrees with the single-colour divided second factorial
moment. This is a finite-rank Bose statistic, not a large-N model.
-/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.SymmetricOccupationMixed
open SymmetricCharacter SymmetricOccupationTail SymmetricOccupationDiagonal

theorem count_pair_le {N k:ℕ}(i j:Fin N)(J:i≠j)(p:Sym (Fin N) k):
    p.val.count i+p.val.count j≤k:=by
  have H:=sum_le_sum_of_subset_of_nonneg (s:=({i,j}:Finset (Fin N))) (t:=univ)
    (Finset.subset_univ _) (f:=fun l ↦p.val.count l) (fun _ _ _ ↦Nat.zero_le _)
  simpa only [sum_pair J,counts p] using H

theorem tail_sum_two {N k r s:ℕ}(i j:Fin N)(J:i≠j):
    (∑p:Sym (Fin N) k,if r≤p.val.count i ∧ s≤p.val.count j then (1:ℕ) else 0)=
      if r+s≤k then dim N (k-r-s) else 0:=by
  by_cases R:r+s≤k
  · rw [if_pos R,←sum_filter,sum_const,nsmul_eq_mul,mul_one,two_tail_card i j J R]
    rfl
  · rw [if_neg R]
    apply sum_eq_zero
    intro p _
    rw [if_neg]
    intro H
    have A:=count_pair_le i j J p
    omega

theorem mixed_sum {N k:ℕ}(i j:Fin N)(J:i≠j):
    (∑p:Sym (Fin N) k,p.val.count i*p.val.count j)=
    ∑r∈range k,∑s∈range k,if r+1+(s+1)≤k then dim N (k-(r+1)-(s+1)) else 0:=by
  calc
    _=∑p:Sym (Fin N) k,
        (∑r∈range k,if r<p.val.count i then (1:ℕ) else 0)*(∑s∈range k,if s<p.val.count j then (1:ℕ) else 0):=by
      apply sum_congr rfl
      intro p _
      rw [layer_count (count_le i p),layer_count (count_le j p)]
    _=∑p:Sym (Fin N) k,∑r∈range k,∑s∈range k,
        if r+1≤p.val.count i ∧ s+1≤p.val.count j then (1:ℕ) else 0:=by
      apply sum_congr rfl
      intro p _
      rw [sum_mul]
      apply sum_congr rfl
      intro r _
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      simp only [Nat.succ_le_iff]
      split_ifs <;> simp_all <;> omega
    _=∑r∈range k,∑s∈range k,∑p:Sym (Fin N) k,
        if r+1≤p.val.count i ∧ s+1≤p.val.count j then (1:ℕ) else 0:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
    _=_:=by
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      exact tail_sum_two i j J

theorem tail_dim {N m:ℕ}(M:0<m):
    (∑s∈range m,dim N (m-(s+1)))=dim (N+1) (m-1):=by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero M.ne'
  have E:(∑s∈range (a+1),dim N (a+1-(s+1)))=(∑s∈range (a+1),dim N (a-s)):=by
    apply sum_congr rfl
    intro s _
    congr 1 <;>omega
  rw [E,show a+1-1=a by omega,←cumulative_dim]
  exact sum_range_reflect (fun s ↦dim N s) (a+1)

theorem inner_triangular(N k r:ℕ)(R:r<k):
    (∑s∈range k,if r+1+(s+1)≤k then dim N (k-(r+1)-(s+1)) else 0)=
    if r+1<k then dim (N+1) (k-(r+1)-1) else 0:=by
  let q:=k-(r+1)
  have Q:q≤k:=Nat.sub_le _ _
  have E:(∑s∈range k,if r+1+(s+1)≤k then dim N (q-(s+1)) else 0)=
      ∑s∈range q,dim N (q-(s+1)):=by
    rw [←sum_filter]
    have F:(range k).filter (fun s ↦r+1+(s+1)≤k)=range q:=by
      ext s
      simp [q]
      omega
    rw [F]
  change (∑s∈range k,if r+1+(s+1)≤k then dim N (q-(s+1)) else 0)=_
  rw [E]
  by_cases H:r+1<k
  · rw [if_pos H]
    exact tail_dim (N:=N) (m:=q) (by unfold q;omega)
  · have F:q=0:=by unfold q;omega
    rw [F,if_neg H]
    simp

theorem mixed_exact {N k:ℕ}(i j:Fin N)(J:i≠j)(K:2≤k):
    (∑p:Sym (Fin N) k,p.val.count i*p.val.count j)=dim (N+2) (k-2):=by
  rw [mixed_sum i j J]
  have H:(∑r∈range k,∑s∈range k,if r+1+(s+1)≤k then dim N (k-(r+1)-(s+1)) else 0)=
      ∑r∈range k,if r+1<k then dim (N+1) (k-(r+1)-1) else 0:=by
    exact sum_congr rfl (fun r R ↦inner_triangular N k r (mem_range.mp R))
  rw [H,←sum_filter]
  have F:(range k).filter (fun r ↦r+1<k)=range (k-1):=by
    ext r
    simp
    omega
  rw [F]
  have E:(∑r∈range (k-1),dim (N+1) (k-(r+1)-1))=∑r∈range (k-1),dim (N+1) (k-1-(r+1)):=by
    apply sum_congr rfl
    intro r R
    congr 1 <;>omega
  rw [E,tail_dim (N:=N+1) (m:=k-1) (by omega),show k-1-1=k-2 by omega]

theorem matched_moments {N k:ℕ}(i j:Fin N)(J:i≠j)(K:2≤k):
    (∑p:Sym (Fin N) k,p.val.count i*p.val.count j)=
    ∑p:Sym (Fin N) k,(p.val.count i).choose 2:=by
  rw [mixed_exact i j J K,choose_exact i K]

#print axioms mixed_exact
#print axioms matched_moments
end AdS5CFT4.Localization.SymmetricOccupationMixed
