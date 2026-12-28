import AdS5CFT4.SUSY.CompactMixedPairNorm
/-! The exact pair-annihilation quadratic forms on arbitrary
finite polynomial superpositions, not just number eigenvectors. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma FA_NB_comm_read{N:ℕ}(p:Color N)(v:Mix N):NB N (FA p v)=FA p (NB N v):=
  LinearMap.congr_fun (comm_zero.mp (flavor_NB_FA p)) v

lemma FA_NF_read{N:ℕ}(p:Color N)(v:Mix N):NF N (FA p v)=FA p (NF N v)-FA p v:=by
  have E:=LinearMap.congr_fun (flavor_NF_FA p) v
  change NF N (FA p v)-FA p (NF N v)= -(FA p v) at E
  rw [sub_eq_iff_eq_add] at E
  rw [E]
  abel

theorem actual_mixed_pair_moment{N:ℕ}(v:Mix N):
    ∑q:Color N,∑p:Color N,normG (BA p (FA q v))=(gram (NB N v) (NF N v)).re:=by
  simp_rw [normG_numberB,FA_NB_comm_read]
  have E(q:Color N):gram (FA q (NB N v)) (FA q v)=gram (NB N v) (FC q (FA q v)):=
    Adj_symm (FC_adjoint q) (NB N v) (FA q v)
  simp_rw [E]
  unfold NF
  simp only [LinearMap.sum_apply,Module.End.mul_apply,gram_sum_right,Complex.re_sum]

theorem actual_reverse_pair_moment{N:ℕ}(v:Mix N):
    ∑q:Color N,∑p:Color N,normG (FA p (BA q v))=(gram (NB N v) (NF N v)).re:=by
  simp_rw [←BA_FA_comm_read]
  rw [Finset.sum_comm]
  exact actual_mixed_pair_moment v

set_option backward.isDefEq.respectTransparency true in
theorem actual_fermion_pair_moment{N:ℕ}(v:Mix N):
    ∑q:Color N,∑p:Color N,normG (FA p (FA q v))=
      normG (NF N v)-(∑p:Color N,normG (FA p v)):=by
  have E(q:Color N):gram (FA q (NF N v)) (FA q v)=gram (NF N v) (FC q (FA q v)):=
    Adj_symm (FC_adjoint q) (NF N v) (FA q v)
  have P(q:Color N):(gram (NF N (FA q v)) (FA q v)).re=
      (gram (NF N v) (FC q (FA q v))).re-normG (FA q v):=by
    rw [FA_NF_read,gram_sub_left,E,Complex.sub_re]
    rfl
  have G:(∑q:Color N,(gram (NF N v) (FC q (FA q v))).re)=normG (NF N v):=by
    have K:NF N v=∑q:Color N,FC q (FA q v):=by
      unfold NF; simp only [LinearMap.sum_apply,Module.End.mul_apply]
    unfold normG
    rw [←Complex.re_sum,←gram_sum_right,←K]
  calc
    _=(∑q:Color N,(gram (NF N (FA q v)) (FA q v)).re):=by simp only [normG_numberF]
    _=(∑q:Color N,(gram (NF N v) (FC q (FA q v))).re)-(∑q:Color N,normG (FA q v)):=by
      rw [←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _=>P q
    _=_:=by rw [G]

#print axioms actual_mixed_pair_moment
#print axioms actual_reverse_pair_moment
#print axioms actual_fermion_pair_moment
end AdS5CFT4.SUSY.CompactMixed
