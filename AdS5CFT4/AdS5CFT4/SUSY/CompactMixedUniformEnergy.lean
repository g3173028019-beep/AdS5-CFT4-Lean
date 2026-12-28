import AdS5CFT4.SUSY.CompactMixedPathBound
/-! Dimension-independent one-loop energy bound for the actual
compact mixed finite-color Hamiltonian. No stable trace basis or
planar limit is used; physical Gauss/center packets are included. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma actual_H_real_read{N:ℕ}(v:Mix N):
    (gram (H N v) v).re=(1/(N:ℝ))*(
      (∑i:Fin N,∑j:Fin N,normG (Bminus i j v))+
      2*(∑i:Fin N,∑j:Fin N,normG (Fminus i j v))) :=by
  rw [actual_norm]
  have E:(1/(N:ℂ))=↑(1/(N:ℝ)):=(Complex.ofReal_div 1 N).symm
  rw [E,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.re_sum]
  rw [Complex.mul_re]
  simp only [Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,Complex.re_sum,normG]

theorem actual_H_bidegree_bound{N:ℕ}(hN:0<N)(v:Mix N)(b f:ℝ)
    (hb:NB N v=(b:ℂ) • v)(hf:NF N v=(f:ℂ) • v):
    (gram (H N v) v).re≤(4*b*f+2*f*(f-1))*normG v:=by
  have KN:0<(N:ℝ):=by exact_mod_cast hN
  have A:=actual_path_norm_bound FA BA v
  rw [actual_reverse_mixed_pair_norm v b f hb hf] at A
  have B:=actual_path_norm_bound BA FA v
  rw [actual_mixed_pair_norm v b f hb hf] at B
  have C:=actual_path_norm_bound FA FA v
  rw [actual_fermion_pair_norm v f hf] at C
  have H1:∑i:Fin N,∑j:Fin N,normG (Bminus i j v)≤
      2*(N:ℝ)*(b*f*normG v+b*f*normG v):=
    (actual_Bminus_bound v).trans (mul_le_mul_of_nonneg_left (add_le_add A B) (by positivity))
  have H2:∑i:Fin N,∑j:Fin N,normG (Fminus i j v)≤(N:ℝ)*(f*(f-1)*normG v):=
    (actual_Fminus_bound v).trans (mul_le_mul_of_nonneg_left C KN.le)
  rw [actual_H_real_read]
  calc
    _≤(1/(N:ℝ))*(2*(N:ℝ)*(b*f*normG v+b*f*normG v)+2*((N:ℝ)*(f*(f-1)*normG v))):=
      mul_le_mul_of_nonneg_left (add_le_add H1 (mul_le_mul_of_nonneg_left H2 (by norm_num))) (by positivity)
    _=_:=by field_simp [KN.ne'];ring

theorem actual_H_eigenvalue_bidegree{N:ℕ}(hN:0<N)(v:Mix N)(hv:v≠0)(b f e:ℝ)
    (hb:NB N v=(b:ℂ) • v)(hf:NF N v=(f:ℂ) • v)(he:H N v=(e:ℂ) • v):
    0≤e∧e≤4*b*f+2*f*(f-1):=by
  have P:=normG_pos v hv
  have K:=normG_real_weight (H N) v e he
  have H:=actual_H_bidegree_bound hN v b f hb hf
  rw [K] at H
  have E:=actual_nonnegative v
  rw [K] at E
  exact ⟨nonneg_of_mul_nonneg_left E P,le_of_mul_le_mul_right H P⟩

theorem actual_H_eigenvalue_length{N:ℕ}(hN:0<N)(v:Mix N)(hv:v≠0)(b f e:ℝ)
    (hb:NB N v=(b:ℂ) • v)(hf:NF N v=(f:ℂ) • v)(he:H N v=(e:ℂ) • v):
    0≤e∧e≤2*(b+f)^2:=by
  have E:=actual_H_eigenvalue_bidegree hN v hv b f e hb hf he
  have F:0≤f:=by
    have K:=normG_F_sum v f hf
    have P:0≤∑p:Color N,normG (FA p v):=Finset.sum_nonneg fun p _=>normG_nonneg _
    rw [K] at P
    exact nonneg_of_mul_nonneg_left P (normG_pos v hv)
  refine ⟨E.1,E.2.trans ?_⟩
  nlinarith [sq_nonneg b]

#print axioms actual_H_bidegree_bound
#print axioms actual_H_eigenvalue_bidegree
#print axioms actual_H_eigenvalue_length
end AdS5CFT4.SUSY.CompactMixed
