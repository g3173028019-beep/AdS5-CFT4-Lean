import AdS5CFT4.Gauge.RindlerUVRoot
/-! Actual equal-radius ultraviolet approach r=r′→∞ in the open
boost KMS strip. Scale by a=(r/L)^2, show the original bulk invariant
Z/a→h−cosh z, then use the positive-log scaling and reciprocal
small-root identity. Only this diagonal UV limit is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set Filter
open scoped Topology
def uvScale(L r:ℝ):ℝ:=(r/L)^2
def invUVScale(L r:ℝ):ℂ:=((L/r)^2:ℝ)
theorem uv_scale_pos {L r:ℝ}(lp:0<L)(rp:L<r):0<uvScale L r:=sq_pos_of_pos (div_pos (lp.trans rp) lp)
theorem uv_inv_identity {L r:ℝ}(lp:0<L)(rp:L<r):
    (uvScale L r:ℂ)⁻¹=invUVScale L r:=by
  unfold invUVScale uvScale
  push_cast;rw [←inv_pow,inv_div]
theorem inv_scale_tendsto(L:ℝ):Tendsto (invUVScale L) atTop (𝓝 0):=by
  have T:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul L).pow 2
  norm_num at T
  have R:Tendsto (fun r:ℝ=>(L/r)^2) atTop (𝓝 0):=by simpa only [div_eq_mul_inv] using T
  have C:=Complex.continuous_ofReal.continuousAt.tendsto.comp R
  change Tendsto (Complex.ofReal ∘ fun r:ℝ=>(L/r)^2) atTop (𝓝 0)
  simpa only [Complex.ofReal_zero] using C
theorem diagonal_bulk_invariant {L r:ℝ}(lp:0<L)(rp:L<r)(h:ℝ)(z:ℂ):
    bulkZ L r r h z=(uvScale L r:ℂ)*chord h z+Complex.cosh z:=by
  unfold bulkZ uvScale chord
  rw [show boostRadius L r*boostRadius L r=(boostRadius L r)^2 by ring,radius_sq lp rp]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr lp.ne'];ring
theorem scaled_diagonal {L r:ℝ}(lp:0<L)(rp:L<r)(h e:ℝ)(z:ℂ):
    (bulkZ L r r h z+(e:ℂ))/(uvScale L r:ℂ)=chord h z+invUVScale L r*(Complex.cosh z+(e:ℂ)):=by
  rw [diagonal_bulk_invariant lp rp]
  unfold uvScale invUVScale
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr lp.ne',Complex.ofReal_ne_zero.mpr (lp.trans rp).ne']
  ring
theorem scaled_diagonal_limit {L:ℝ}(lp:0<L)(h e:ℝ)(z:ℂ):
    Tendsto (fun r=> (bulkZ L r r h z+(e:ℂ))/(uvScale L r:ℂ)) atTop (𝓝 (chord h z)):=by
  have T:=(tendsto_const_nhds (x:=chord h z)).add ((inv_scale_tendsto L).mul_const (Complex.cosh z+(e:ℂ)))
  simp only [zero_mul,add_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop L] with r rp
  exact (scaled_diagonal lp rp h e z).symm
theorem product_scaled_limit {L h:ℝ}(lp:0<L)(H:1≤h){z:ℂ}(Z:z∈strip):
    Tendsto (fun r=>productRoot (bulkZ L r r h z)/(uvScale L r:ℂ)) atTop (𝓝 (chord h z)):=by
  have S:=chord_slit H Z
  have C:ContinuousAt Complex.log (chord h z):=(Complex.differentiableAt_log S).continuousAt
  have A:=C.tendsto.comp (scaled_diagonal_limit lp h (-1) z)
  have B:=C.tendsto.comp (scaled_diagonal_limit lp h 1 z)
  have M:=((A.add B).div_const 2)
  have E: (Complex.log (chord h z)+Complex.log (chord h z))/2=Complex.log (chord h z):=by ring
  rw [E] at M
  have T:=Complex.continuous_exp.continuousAt.tendsto.comp M
  rw [Complex.exp_log (Complex.slitPlane_ne_zero S)] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop L] with r rp
  have E:=bulk_slit lp rp rp H Z
  simpa only [Function.comp_apply,Complex.ofReal_neg,Complex.ofReal_one,sub_eq_add_neg] using
    (positive_scaled_product (uv_scale_pos lp rp) (Complex.slitPlane_ne_zero E.1) (Complex.slitPlane_ne_zero E.2)).symm
theorem small_scaled_limit {L h:ℝ}(lp:0<L)(H:1≤h){z:ℂ}(Z:z∈strip):
    Tendsto (fun r=>(uvScale L r:ℂ)*smallRoot (bulkZ L r r h z)) atTop (𝓝 ((2*chord h z)⁻¹)):=by
  have A:=scaled_diagonal_limit lp h 0 z
  simp only [Complex.ofReal_zero,add_zero] at A
  have B:=product_scaled_limit lp H Z
  have C:=A.add B
  rw [←two_mul] at C
  have D:=C.inv₀ (mul_ne_zero (by norm_num) (Complex.slitPlane_ne_zero (chord_slit H Z)))
  apply D.congr'
  filter_upwards [eventually_gt_atTop L] with r rp
  have E:=bulk_slit lp rp rp H Z
  exact (scaled_small_root (uv_scale_pos lp rp) (Complex.slitPlane_ne_zero E.1) (Complex.slitPlane_ne_zero E.2)).symm
theorem small_root_UV_zero {L h:ℝ}(lp:0<L)(H:1≤h){z:ℂ}(Z:z∈strip):
    Tendsto (fun r=>smallRoot (bulkZ L r r h z)) atTop (𝓝 0):=by
  have T:=(inv_scale_tendsto L).mul (small_scaled_limit lp H Z)
  rw [zero_mul] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop L] with r rp
  rw [←uv_inv_identity lp rp,←mul_assoc]
  simp [(Complex.ofReal_ne_zero.mpr (uv_scale_pos lp rp).ne')]
#print axioms small_scaled_limit
#print axioms small_root_UV_zero
end AdS5CFT4.Gauge.Rindler
