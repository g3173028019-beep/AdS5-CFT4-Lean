import AdS5CFT4.Localization.WilsonBoundaryLuscherBinding
import AdS5CFT4.Perturbative.EuclideanCuspCutoff
/-! Independent ray-integral normalization of the selected signed
mirror contribution. We compare the actual leading normalized
limits, not assume the full boundary TBA at all angles. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

lemma commonF_error{g:ℝ}(G:0<g)(T:g≤1/20):|commonF g-1|≤16*π^2*g^2:=by
  have H:|(mean g).re|≤8*π^2*g^2:=(Complex.abs_re_le_norm _).trans (mean_quad g)
  have J:8*π^2*g^2≤1:=by
    have P:π^2≤16:=by nlinarith [Real.pi_pos,Real.pi_lt_four]
    have G2:g^2≤(1/20:ℝ)^2:=pow_le_pow_left₀ G.le T _
    calc
      _≤8*16*(1/20:ℝ)^2:=by gcongr
      _≤1:=by norm_num
  exact (Real.abs_exp_sub_one_le (H.trans J)).trans (by linarith)
lemma commonF_bound{g:ℝ}(G:0<g)(T:g≤1/20):|commonF g|≤2:=by
  have H:=commonF_error G T
  have J:16*π^2*g^2≤1:=by
    have P:π^2≤16:=by nlinarith [Real.pi_pos,Real.pi_lt_four]
    have G2:g^2≤(1/20:ℝ)^2:=pow_le_pow_left₀ G.le T _
    calc
      _≤16*16*(1/20:ℝ)^2:=by gcongr
      _≤1:=by norm_num
  calc
    _≤|commonF g-1|+1:=by
      simpa using (abs_add_le (commonF g-1) 1)
    _≤2:=by linarith

theorem normalized_error{g φ:ℝ}(G:0<g)(T:g≤1/20)(θ:ℝ):
    |sourceEnergy g φ θ/g^2-2*φ*(Real.cos φ-Real.cos θ)/Real.sin φ|
      ≤(4 * |pref φ θ| *(16*π^2*|φ/2|+2*(16+128*π^2)*Btail))*g^2:=by
  have E:sourceEnergy g φ θ/g^2-2*φ*(Real.cos φ-Real.cos θ)/Real.sin φ=
      4*pref φ θ*((commonF g-1)*(-φ/2)+commonF g*errorSum g φ):=by
    unfold sourceEnergy pref
    field_simp [G.ne']
    <;> ring
  rw [E,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4)]
  rw [mul_assoc (4 * |pref φ θ|)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,show -φ/2= -(φ/2) by ring,abs_neg]
  have H:=mul_le_mul_of_nonneg_right (commonF_error G T) (abs_nonneg (φ/2))
  have B:=error_sum_bound G T φ
  have B':0≤(16+128*π^2)*g^2*Btail:=(abs_nonneg _).trans B
  have J:=mul_le_mul (commonF_bound G T) B (abs_nonneg _) (by norm_num:(0:ℝ)≤2)
  calc
    _≤16*π^2*g^2*|φ/2|+2*((16+128*π^2)*g^2*Btail):=add_le_add H J
    _=_:=by ring

theorem independent_oneLoop{φ:ℝ}(P:0<φ)(Q:φ<π)(θ:ℝ):
    Tendsto (fun g:ℝ=>sourceEnergy g φ θ/g^2) (𝓝[>] 0)
      (𝓝 (2*φ*(Real.cos φ-Real.cos θ)/Real.sin φ)) ∧
    Tendsto (fun L:ℝ=>AdS5CFT4.Perturbative.EuclideanCusp.cuspCut (8*π^2) 1 φ θ L/L)
      atTop (𝓝 (2*φ*(Real.cos φ-Real.cos θ)/Real.sin φ)):=by
  refine ⟨physical_weak_cusp P Q θ,?_⟩
  have H:=AdS5CFT4.Perturbative.EuclideanCusp.actual_cusp_oneLoop (8*π^2) 1 φ θ P Q
  convert H using 2
  field_simp [Real.pi_ne_zero]
  ring

#print axioms normalized_error
#print axioms independent_oneLoop
end AdS5CFT4.Localization.BoundaryDressing
