import AdS5CFT4.Protected.ShearSourceAbel
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Exact nonzero-transfer shear-source vertex and uniform transverse smearing bound
The physical partial stress calculated with two true BF legs is now a
strictly positive profile times its orientation and the independently fixed
normalization. The 1/r² pointwise-to-L¹ ratio will bound the full two-vertex
exchange in the zero-helicity-tensor transfer plane. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearSlice
open Real Set Filter MeasureTheory Contact EinsteinShear
open scoped Topology
private lemma parameter_D {p w t:ℝ} (hp:0≤p) (hw:0<w) (ht:0<t):
    HasDerivAt (fun x=>factor 4 p x t) (-4*factor 5 p w t) w:=by
  have M:0 ≤ massShift p t:=by unfold massShift;positivity
  have P:0<w+massShift p t:=by positivity
  have H:=(hasDerivAt_const w (tag t)).div (((hasDerivAt_id w).add_const (massShift p t)).pow 4) (by dsimp;positivity)
  apply H.congr_deriv;unfold factor;simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply];field_simp [P.ne'] <;> ring

theorem mean_D {p w:ℝ} (hp:0≤p) (hw:0<w):HasDerivAt (mean 4 p) (-4*mean 5 p w) w:=by
  have H:Integrable (fun t=> -4*factor 5 p w t) rayMeasure ∧ HasDerivAt (mean 4 p) (∫ t,-4*factor 5 p w t ∂rayMeasure) w:=by
    apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun x t=>factor 4 p x t) (F':=fun x t=>-4*factor 5 p x t) (bound:=fun t=>4/(w/2)^5*tag t)
      (s:=Ioi (w/2)) (Ioi_mem_nhds (by linarith))
    · exact .of_forall fun x=>by apply Measurable.aestronglyMeasurable;unfold factor tag massShift;fun_prop
    · exact factorL1 hw hp _
    · apply Measurable.aestronglyMeasurable;unfold factor tag massShift;fun_prop
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      change 0<t at ht
      intro x hx;change w/2<x at hx
      have T:0≤tag t:=by unfold tag;positivity
      have M:0 ≤ massShift p t:=by unfold massShift;positivity
      have P:0<x+massShift p t:=by linarith
      unfold factor;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤tag t/(x+massShift p t)^5)]
      norm_num
      have B:=div_le_div_of_nonneg_left T (pow_pos (half_pos hw) 5) (pow_le_pow_left₀ (half_pos hw).le (show w/2≤x+massShift p t by linarith) 5)
      calc 4*(tag t/(x+massShift p t)^5)≤4*(tag t/(w/2)^5):=by linarith only [B]
           _=_:=by ring
    · exact tag_L1.const_mul _
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      intro x hx;exact parameter_D hp (lt_trans (half_pos hw) hx) ht
  simpa only [mean,integral_const_mul] using H.2

private lemma sep (a b:Plane):0≤d2 a b:=by unfold d2;positivity
lemma specTailL1 (a b:Plane) (Vne:V a b≠0) {w:ℝ} (hw:0<w):IntegrableOn (spec a b) (Ioi w):=by
  apply Integrable.of_integral_ne_zero;rw [tail_identity hw];exact mul_ne_zero (div_ne_zero Vne pi_ne_zero) (mean_pos (sep a b) hw _).ne'
theorem resolved (a b:Plane) (Vne:V a b≠0) {w:ℝ} (hw:0<w):
    spec a b w=(4*V a b/π)*mean 5 (d2 a b) w:=by
  let f:=spec a b
  let T:=fun x:ℝ=>∫ y in Ioi x,f y
  have Q:T=ᶠ[𝓝 w] fun x=>V a b/π*mean 4 (d2 a b) x:=by
    filter_upwards [lt_mem_nhds hw] with x hx using tail_identity hx a b
  have S:T=ᶠ[𝓝 w] fun x=>(∫ y in Ioi w,f y)-(∫ y in w..x,f y):=by
    filter_upwards [lt_mem_nhds hw] with x hx
    have M:=intervalIntegral.integral_interval_add_Ioi (specTailL1 a b Vne hw) (specTailL1 a b Vne hx)
    dsimp only [T,f];linarith only [M]
  have R:HasDerivAt (fun x=>∫ y in w..x,f y) (f w) w:=
    intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl) (spec_meas a b).stronglyMeasurableAtFilter (spec_cont a b hw)
  have H:=((hasDerivAt_const w (∫ y in Ioi w,f y)).sub R).congr_of_eventuallyEq S
  have C:=((mean_D (p:=d2 a b) (sep a b) hw).const_mul (V a b/π)).congr_of_eventuallyEq Q
  have E:=H.unique C;dsimp only [f] at E;linear_combination -E

def profile (p z:ℝ) (x v:Plane):=(4/π)*z*mean 5 p (z^2+d2 v x)
theorem vertex_shape (a b x v:Plane) (Vne:V a b≠0) {z:ℝ} (hz:0<z):
    actual z a b x v=V a b*profile (d2 a b) z x v:=by
  rw [radial_slice hz,resolved a b Vne (by unfold d2;positivity),profile];ring
lemma profile_pos {p z:ℝ} (hp:0≤p) (hz:0<z) (x v:Plane):0<profile p z x v:=by
  have H:0<z^2+d2 v x:=by unfold d2;positivity
  unfold profile;exact mul_pos (mul_pos (by positivity) hz) (mean_pos hp H _)
theorem total_profile (a b x:Plane) (Vne:V a b≠0) {z:ℝ} (hz:0<z):
    (∫ v,profile (d2 a b) z x v)=shapeZ (d2 a b) z:=by
  have T:=true_plane_total hz a b x
  simp_rw [vertex_shape a b x _ Vne hz] at T
  rw [integral_const_mul,true_source hz (by decide:(0:Fin 4)≠1),dist4] at T
  have E:d2 x x=0:=by simp [d2]
  rw [E,add_zero] at T
  change V a b*(∫ v,profile (d2 a b) z x v)=V a b*shapeZ (d2 a b) z at T
  exact mul_left_cancel₀ Vne T
theorem uniform_bound {p z:ℝ} (hp:0≤p) (hz:0<z) (x v:Plane):
    profile p z x v≤(4/(π*z^2))*shapeZ p z:=by
  have L:0<z^2+d2 v x:=by unfold d2;positivity
  have M:mean 5 p (z^2+d2 v x)≤(1/z^2)*mean 4 p (z^2):=by
    unfold mean;rw [←integral_const_mul];apply integral_mono_ae (factorL1 L hp _) ((factorL1 (sq_pos_of_pos hz) hp _).const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    change 0<t at ht;have T:0≤tag t:=by unfold tag;positivity
    have A:0 ≤ massShift p t:=by unfold massShift;positivity
    have Q:0≤d2 v x:=by unfold d2;positivity
    unfold factor;rw [one_div_mul_eq_div,div_div]
    apply div_le_div_of_nonneg_left T (by positivity)
    rw [pow_succ _ 4];gcongr <;> linarith
  have H:shapeZ p z=z*mean 4 p (z^2):=by unfold shapeZ mean;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with t;unfold shape factor tag massShift;ring
  rw [profile,H];calc _≤(4/π)*z*((1/z^2)*mean 4 p (z^2)):=mul_le_mul_of_nonneg_left M (by positivity)
                      _=_:=by field_simp [hz.ne',pi_ne_zero] <;> ring
end AdS5CFT4.Protected.Witten.ShearSlice
#print axioms AdS5CFT4.Protected.Witten.ShearSlice.vertex_shape
#print axioms AdS5CFT4.Protected.Witten.ShearSlice.uniform_bound
