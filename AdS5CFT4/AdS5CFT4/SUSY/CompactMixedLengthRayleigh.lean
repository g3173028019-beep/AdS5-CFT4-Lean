import AdS5CFT4.SUSY.CompactMixedUniformEnergy
import AdS5CFT4.SUSY.CompactMixedPairMoment
/-! Uniform physical length bound on the entire actual quadratic
form, including superpositions of different scalar/fermion
numbers in one total length. Independent of the gauge rank. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma normG_symm_cross{N:ℕ}(u v:Mix N):(gram u v).re=(gram v u).re:=by
  have E:=congrArg Complex.re (gram_hermitian u v)
  simpa using E
lemma normG_length_read{N:ℕ}(v:Mix N):
    normG (flavorLength N v)=normG (NB N v)+normG (NF N v)+2*(gram (NB N v) (NF N v)).re:=by
  simp only [flavorLength,LinearMap.add_apply,normG_add]
  rw [←normG_symm_cross (NB N v) (NF N v)]
  ring

theorem actual_H_length_quadratic_bound{N:ℕ}(hN:0<N)(v:Mix N):
    (gram (H N v) v).re≤2*normG (flavorLength N v)-
      2*normG (NB N v)-2*(∑p:Color N,normG (FA p v)):=by
  have KN:0<(N:ℝ):=by exact_mod_cast hN
  have A:=actual_path_norm_bound FA BA v
  rw [actual_reverse_pair_moment] at A
  have B:=actual_path_norm_bound BA FA v
  rw [actual_mixed_pair_moment] at B
  have C:=actual_path_norm_bound FA FA v
  rw [actual_fermion_pair_moment] at C
  have H1:∑i:Fin N,∑j:Fin N,normG (Bminus i j v)≤
      2*(N:ℝ)*((gram (NB N v) (NF N v)).re+(gram (NB N v) (NF N v)).re):=
    (actual_Bminus_bound v).trans (mul_le_mul_of_nonneg_left (add_le_add A B) (by positivity))
  have H2:∑i:Fin N,∑j:Fin N,normG (Fminus i j v)≤(N:ℝ)*
      (normG (NF N v)-∑p:Color N,normG (FA p v)):=
    (actual_Fminus_bound v).trans (mul_le_mul_of_nonneg_left C KN.le)
  rw [actual_H_real_read]
  calc
    _≤(1/(N:ℝ))*(2*(N:ℝ)*((gram (NB N v) (NF N v)).re+(gram (NB N v) (NF N v)).re)+
      2*((N:ℝ)*(normG (NF N v)-∑p:Color N,normG (FA p v)))):=
      mul_le_mul_of_nonneg_left (add_le_add H1 (mul_le_mul_of_nonneg_left H2 (by norm_num))) (by positivity)
    _=_:=by rw [normG_length_read];field_simp [KN.ne'];ring

lemma normG_real_smul{N:ℕ}(v:Mix N)(r:ℝ):normG ((r:ℂ) • v)=r^2*normG v:=by
  unfold normG
  rw [gram_smul_left,gram_smul_right]
  have E:star (r:ℂ)=(r:ℂ):=Complex.conj_ofReal r
  rw [E]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  ring

theorem actual_length_Rayleigh_bound{N:ℕ}(hN:0<N)(v:Mix N)(l:ℝ)
    (hl:flavorLength N v=(l:ℂ) • v):
    0≤(gram (H N v) v).re∧(gram (H N v) v).re≤2*l^2*normG v:=by
  have E:=actual_H_length_quadratic_bound hN v
  rw [hl,normG_real_smul] at E
  have P:=normG_nonneg (NB N v)
  have Q:0≤∑p:Color N,normG (FA p v):=Finset.sum_nonneg fun p _=>normG_nonneg _
  refine ⟨actual_nonnegative v,?_⟩
  linarith

theorem actual_length_spectrum_bound{N:ℕ}(hN:0<N)(v:Mix N)(hv:v≠0)(l:ℝ)(e:ℂ)
    (hl:flavorLength N v=(l:ℂ) • v)(he:H N v=e • v):
    e.im=0∧0≤e.re∧e.re≤2*l^2:=by
  have P:=normG_pos v hv
  have G:gram v v≠0:=by intro E;rw [normG,E,Complex.zero_re] at P;linarith
  have E:=actual_flavor_Hadj N v v
  rw [he,gram_smul_left,gram_smul_right] at E
  have J:star e=e:=mul_right_cancel₀ G E
  have K:=congrArg Complex.im J
  have him:e.im=0:=by simp at K;linarith
  have L:e=(e.re:ℂ):=by apply Complex.ext <;>simp [him]
  have R:=actual_length_Rayleigh_bound hN v l hl
  rw [L] at he
  have T:=normG_real_weight (H N) v e.re he
  rw [T] at R
  exact ⟨him,nonneg_of_mul_nonneg_left R.1 P,le_of_mul_le_mul_right R.2 P⟩

#print axioms actual_H_length_quadratic_bound
#print axioms actual_length_Rayleigh_bound
#print axioms actual_length_spectrum_bound
end AdS5CFT4.SUSY.CompactMixed
