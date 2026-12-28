import AdS5CFT4.SUSY.CompactMixedGramBound
import AdS5CFT4.SUSY.CompactFlavorPairWeights
/-! Exact all-color annihilation norm sums on true boson/fermion
number packets, including the f(f−1) Pauli factor. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma normG_numberB{N:ℕ}(v:Mix N):
    ∑p:Color N,normG (BA p v)=(gram (NB N v) v).re:=by
  unfold NB normG
  simp only [LinearMap.sum_apply,Module.End.mul_apply,gram_sum_left,Complex.re_sum]
  apply Finset.sum_congr rfl;intro p _
  rw [BC_adjoint p (BA p v) v]
lemma normG_numberF{N:ℕ}(v:Mix N):
    ∑p:Color N,normG (FA p v)=(gram (NF N v) v).re:=by
  unfold NF normG
  simp only [LinearMap.sum_apply,Module.End.mul_apply,gram_sum_left,Complex.re_sum]
  apply Finset.sum_congr rfl;intro p _
  rw [FC_adjoint p (FA p v) v]

lemma normG_real_weight{N:ℕ}(A:Op N)(v:Mix N)(b:ℝ)(h:A v=(b:ℂ) • v):
    (gram (A v) v).re=b*normG v:=by
  rw [h,gram_smul_left]
  have E:star (b:ℂ)=(b:ℂ):=Complex.conj_ofReal b
  rw [E,Complex.mul_re]
  simp [normG]

lemma normG_B_sum{N:ℕ}(v:Mix N)(b:ℝ)(h:NB N v=(b:ℂ) • v):
    ∑p:Color N,normG (BA p v)=b*normG v:=by
  rw [normG_numberB,normG_real_weight _ v b h]
lemma normG_F_sum{N:ℕ}(v:Mix N)(f:ℝ)(h:NF N v=(f:ℂ) • v):
    ∑p:Color N,normG (FA p v)=f*normG v:=by
  rw [normG_numberF,normG_real_weight _ v f h]

lemma NB_after_FA{N:ℕ}(v:Mix N)(b:ℝ)(h:NB N v=(b:ℂ) • v)(p:Color N):
    NB N (FA p v)=(b:ℂ) • FA p v:=by
  exact by simpa using flavor_weight_change (B:=FA p) (q:=0) (by rw [zero_smul];exact flavor_NB_FA p) h

lemma NF_after_FA{N:ℕ}(v:Mix N)(f:ℝ)(h:NF N v=(f:ℂ) • v)(p:Color N):
    NF N (FA p v)=((f-1:ℝ):ℂ) • FA p v:=by
  have E:=flavor_weight_change (B:=FA p) (q:= -1) (by
    rw [flavor_NF_FA];apply LinearMap.ext;intro w
    simp [LinearMap.neg_apply,LinearMap.smul_apply]) h
  simpa [sub_eq_add_neg] using E

theorem actual_mixed_pair_norm{N:ℕ}(v:Mix N)(b f:ℝ)
    (hb:NB N v=(b:ℂ) • v)(hf:NF N v=(f:ℂ) • v):
    ∑q:Color N,∑p:Color N,normG (BA p (FA q v))=b*f*normG v:=by
  simp_rw [normG_B_sum _ b (NB_after_FA v b hb _)]
  rw [←Finset.mul_sum,normG_F_sum v f hf]
  ring

theorem actual_fermion_pair_norm{N:ℕ}(v:Mix N)(f:ℝ)(hf:NF N v=(f:ℂ) • v):
    ∑q:Color N,∑p:Color N,normG (FA p (FA q v))=f*(f-1)*normG v:=by
  simp_rw [normG_F_sum _ (f-1) (NF_after_FA v f hf _)]
  rw [←Finset.mul_sum,normG_F_sum v f hf]
  ring

lemma BA_FA_comm_read{N:ℕ}(p q:Color N)(v:Mix N):BA p (FA q v)=FA q (BA p v):=
  LinearMap.congr_fun (cross_BAFA p q) v

theorem actual_reverse_mixed_pair_norm{N:ℕ}(v:Mix N)(b f:ℝ)
    (hb:NB N v=(b:ℂ) • v)(hf:NF N v=(f:ℂ) • v):
    ∑q:Color N,∑p:Color N,normG (FA p (BA q v))=b*f*normG v:=by
  simp_rw [←BA_FA_comm_read]
  rw [Finset.sum_comm]
  exact actual_mixed_pair_norm v b f hb hf

#print axioms actual_mixed_pair_norm
#print axioms actual_fermion_pair_norm
#print axioms actual_reverse_mixed_pair_norm
end AdS5CFT4.SUSY.CompactMixed
