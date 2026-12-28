import AdS5CFT4.Localization.SymmetricOccupationTail
/-! # Exact first and second moments of a single Bose occupation
Use finite layer counting on the true symmetric multiset alphabet,
then the independently proved tail-removal bijection. The first
moment and falling-factorial second moment are exact binomial
coefficients. These occupation statistics are not the statistics
of k distinguishable draws from N colours.
-/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.SymmetricOccupationDiagonal
open SymmetricCharacter SymmetricOccupationTail

theorem filter_range {k m:ℕ}(M:m≤k):
    (range k).filter (fun r ↦r<m)=range m:=by
  ext r
  simp
  omega

theorem layer_count {k m:ℕ}(M:m≤k):
    (∑r∈range k,if r<m then (1:ℕ) else 0)=m:=by
  rw [←sum_filter,filter_range M,sum_const,card_range,nsmul_eq_mul,mul_one]
  rfl

theorem layer_choose {k m:ℕ}(M:m≤k):
    (∑r∈range k,if r<m then r else 0)=m.choose 2:=by
  rw [←sum_filter,filter_range M,sum_range_id,Nat.choose_two_right]

theorem tail_sum {N k r:ℕ}(i:Fin N)(R:r≤k):
    (∑p:Sym (Fin N) k,if r≤p.val.count i then (1:ℕ) else 0)=dim N (k-r):=by
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,tail_card i R]
  rfl

theorem first_sum {N k:ℕ}(i:Fin N):
    (∑p:Sym (Fin N) k,p.val.count i)=∑r∈range k,dim N (k-(r+1)):=by
  calc
    _=∑p:Sym (Fin N) k,∑r∈range k,if r<p.val.count i then (1:ℕ) else 0:=by
      exact sum_congr rfl (fun p _ ↦(layer_count (count_le i p)).symm)
    _=∑r∈range k,∑p:Sym (Fin N) k,if r+1≤p.val.count i then (1:ℕ) else 0:=by
      rw [sum_comm]
      simp only [Nat.succ_le_iff]
    _=_:=by
      apply sum_congr rfl
      intro r R
      exact tail_sum i (Nat.succ_le_of_lt (mem_range.mp R))

theorem choose_sum {N k:ℕ}(i:Fin N):
    (∑p:Sym (Fin N) k,(p.val.count i).choose 2)=∑r∈range k,r*dim N (k-(r+1)):=by
  calc
    _=∑p:Sym (Fin N) k,∑r∈range k,if r<p.val.count i then r else 0:=by
      exact sum_congr rfl (fun p _ ↦(layer_choose (count_le i p)).symm)
    _=∑r∈range k,∑p:Sym (Fin N) k,r*(if r+1≤p.val.count i then 1 else 0):=by
      rw [sum_comm]
      simp only [Nat.succ_le_iff,mul_ite,mul_one,mul_zero]
    _=_:=by
      apply sum_congr rfl
      intro r R
      rw [←mul_sum,tail_sum i (Nat.succ_le_of_lt (mem_range.mp R))]

theorem first_exact {N k:ℕ}(i:Fin N)(K:0<k):
    (∑p:Sym (Fin N) k,p.val.count i)=dim (N+1) (k-1):=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero K.ne'
  rw [first_sum]
  have E:(∑r∈range (m+1),dim N (m+1-(r+1)))=(∑r∈range (m+1),dim N (m-r)):=by
    apply sum_congr rfl
    intro r R
    congr 1
    omega
  rw [E,show m+1-1=m by omega,←cumulative_dim]
  exact sum_range_reflect (fun r ↦dim N r) (m+1)

theorem weighted_dim(N m:ℕ):
    (∑r∈range (m+1),(m+1-r)*dim N r)=dim (N+2) m:=by
  induction m with
  | zero=>simp [dim_multi,Nat.multichoose_zero_right]
  | succ m ih=>
    rw [show m.succ+1=m+1+1 by rfl,sum_range_succ]
    have E:(∑r∈range (m+1),(m+1+1-r)*dim N r)=
        (∑r∈range (m+1),(m+1-r)*dim N r)+(∑r∈range (m+1),dim N r):=by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro r R
      have D:r≤m+1:=(mem_range.mp R).le
      rw [show m+1+1-r=m+1-r+1 by omega,Nat.add_mul,one_mul]
    rw [E,ih,cumulative_dim,show m+1+1-(m+1)=1 by omega,one_mul]
    have H:=cumulative_dim N (m+1)
    rw [sum_range_succ,cumulative_dim] at H
    have G:dim (N+2) m+dim (N+1) (m+1)=dim (N+2) (m+1):=by
      simp only [dim_multi]
      rw [show N+2=N+1+1 by omega,Nat.multichoose_succ_succ (N+1) m]
      omega
    omega

theorem choose_exact {N k:ℕ}(i:Fin N)(K:2≤k):
    (∑p:Sym (Fin N) k,(p.val.count i).choose 2)=dim (N+2) (k-2):=by
  obtain ⟨m,rfl⟩:∃m:ℕ,k=m+2:=⟨k-2,by omega⟩
  rw [choose_sum]
  have E:(∑r∈range (m+2),r*dim N (m+2-(r+1)))=
      ∑r∈range (m+2),(m+1-r)*dim N r:=by
    rw [←sum_range_reflect (fun r ↦(m+1-r)*dim N r)]
    apply sum_congr rfl
    intro r R
    have H:r<m+2:=mem_range.mp R
    rw [show m+2-1-r=m+2-(r+1) by omega,show m+1-(m+2-(r+1))=r by omega]
  rw [E,show m+2=m+1+1 by omega,sum_range_succ]
  simp only [Nat.sub_self,zero_mul,add_zero]
  rw [weighted_dim]
  congr 1 <;>omega

theorem first_ratio {N k:ℕ}(N0:0<N)(K:0<k):
    N*dim (N+1) (k-1)=k*dim N k:=by
  simp only [dimension]
  have H:=Nat.choose_succ_right_eq (N+k-1) (k-1)
  rw [Nat.sub_add_cancel K,show N+k-1-(k-1)=N by omega] at H
  rw [show N+1+(k-1)-1=N+k-1 by omega]
  simpa only [Nat.mul_comm] using H.symm

theorem second_ratio {N k:ℕ}(N0:0<N)(K:2≤k):
    (N+1)*dim (N+2) (k-2)=(k-1)*dim (N+1) (k-1):=by
  have H:=first_ratio (N:=N+1) (k:=k-1) (by omega) (by omega)
  rw [show k-1-1=k-2 by omega] at H
  exact H

#print axioms first_exact
#print axioms choose_exact
#print axioms first_ratio
#print axioms second_ratio
end AdS5CFT4.Localization.SymmetricOccupationDiagonal
