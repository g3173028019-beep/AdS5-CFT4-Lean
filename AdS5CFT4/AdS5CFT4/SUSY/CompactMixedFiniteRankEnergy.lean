import AdS5CFT4.SUSY.CompactMixedLengthRayleigh
/-! At fixed finite color the actual number of odd entry modes
gives a stronger linear-in-length energy cap than the uniform
quadratic estimate. This uses the actual Pauli CAR per mode. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma actual_odd_mode_norm_sum{N:ℕ}(p:Color N)(v:Mix N):
    normG (FA p v)+normG (FC p v)=normG v:=by
  unfold normG
  rw [Adj_symm (FC_adjoint p) v (FA p v),FC_adjoint p v (FC p v)]
  rw [←Complex.add_re,←gram_add_right]
  have E:=LinearMap.congr_fun (FAFC_anti p p) v
  change FA p (FC p v)+FC p (FA p v)=δ p p • v at E
  rw [show FC p (FA p v)+FA p (FC p v)=v by rw [add_comm,E];simp [δ]]

theorem actual_NF_norm_cap{N:ℕ}(v:Mix N):
    ∑p:Color N,normG (FA p v)≤(N:ℝ)^2*normG v:=by
  calc
    _≤∑p:Color N,normG v:=by
      apply Finset.sum_le_sum;intro p _
      have E:=actual_odd_mode_norm_sum p v
      have P:=normG_nonneg (FC p v)
      linarith
    _=_:=by simp [Finset.sum_const,Color,nsmul_eq_mul,pow_two]

lemma gram_real_left{N:ℕ}(u v:Mix N)(r:ℝ):
    (gram ((r:ℂ) • u) v).re=r*(gram u v).re:=by
  rw [gram_smul_left]
  have E:star (r:ℂ)=(r:ℂ):=Complex.conj_ofReal r
  rw [E,Complex.mul_re]
  simp
lemma gram_real_right{N:ℕ}(u v:Mix N)(r:ℝ):
    (gram u ((r:ℂ) • v)).re=r*(gram u v).re:=by
  rw [gram_smul_right,Complex.mul_re]
  simp

theorem actual_fixed_rank_linear_energy{N:ℕ}(hN:0<N)(v:Mix N)(l:ℝ)(hL:0≤l)
    (hl:flavorLength N v=(l:ℂ) • v):
    (gram (H N v) v).re≤4*(N:ℝ)^2*l*normG v:=by
  have R:=actual_H_length_quadratic_bound hN v
  rw [hl,normG_real_smul] at R
  have E:NB N v=(l:ℂ) • v-NF N v:=by
    change NB N v+NF N v=(l:ℂ) • v at hl
    exact (eq_sub_of_add_eq hl)
  have L:normG (NB N v)=l^2*normG v+normG (NF N v)-
      2*l*(∑p:Color N,normG (FA p v)):=by
    rw [E,normG_sub,normG_real_smul,gram_real_left,gram_real_right,
      normG_numberF,←normG_symm_cross (NF N v) v]
    ring
  rw [L] at R
  have A:=actual_NF_norm_cap v
  have B:0≤∑p:Color N,normG (FA p v):=Finset.sum_nonneg fun p _=>normG_nonneg _
  have C:=normG_nonneg (NF N v)
  have K:=mul_le_mul_of_nonneg_left A (show 0≤4*l by positivity)
  nlinarith

theorem actual_fixed_rank_linear_spectrum{N:ℕ}(hN:0<N)(v:Mix N)(hv:v≠0)(l e:ℝ)
    (hL:0≤l)(hl:flavorLength N v=(l:ℂ) • v)(he:H N v=(e:ℂ) • v):
    0≤e∧e≤4*(N:ℝ)^2*l:=by
  have P:=normG_pos v hv
  have E:=normG_real_weight (H N) v e he
  have R:=actual_fixed_rank_linear_energy hN v l hL hl
  have A:=actual_nonnegative v
  rw [E] at R A
  exact ⟨nonneg_of_mul_nonneg_left A P,le_of_mul_le_mul_right R P⟩

#print axioms actual_NF_norm_cap
#print axioms actual_fixed_rank_linear_energy
#print axioms actual_fixed_rank_linear_spectrum
end AdS5CFT4.SUSY.CompactMixed
