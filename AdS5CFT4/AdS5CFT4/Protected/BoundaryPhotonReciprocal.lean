import AdS5CFT4.Protected.BoundaryPhotonSchwinger
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact reciprocal Schwinger parameter change, with true
one-dimensional Jacobian. It supplies both the Maxwell radial
Bessel recurrence and the logarithmic UV subtraction. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real MeasureTheory Set Filter
open scoped Topology
lemma reciprocal_jet(a:ℝ){s:ℝ}(hs:0<s):HasDerivAt (fun t:ℝ=>a/t) (-a/s^2) s:=by
  convert (hasDerivAt_inv hs.ne').const_mul a using 1
  · funext t;ring
  · ring
lemma reciprocal_inj(a:ℝ)(ha:0<a):InjOn (fun t:ℝ=>a/t) (Ioi 0):=by
  intro x hx y hy H
  have X:0<x:=hx
  have Y:0<y:=hy
  field_simp [X.ne',Y.ne'] at H
  nlinarith
lemma reciprocal_image(a:ℝ)(ha:0<a):(fun t:ℝ=>a/t) '' Ioi 0=Ioi 0:=by
  ext y;constructor
  · rintro ⟨x,hx,rfl⟩;exact div_pos ha hx
  · intro hy;have Y:0<y:=hy
    refine ⟨a/y,div_pos ha Y,?_⟩
    field_simp [ha.ne',Y.ne']
lemma reciprocal_small_image(a:ℝ)(ha:0<a):(fun t:ℝ=>a/t) '' Ioo 0 1=Ioi a:=by
  ext y;constructor
  · rintro ⟨x,hx,rfl⟩
    exact (lt_div_iff₀ hx.1).mpr (by nlinarith [mul_pos ha (sub_pos.mpr hx.2)])
  · intro hy
    have Y:0<y:=lt_trans ha hy
    refine ⟨a/y,⟨div_pos ha Y,(div_lt_one Y).mpr hy⟩,?_⟩
    field_simp [ha.ne',Y.ne']
theorem actual_reciprocal(a:ℝ)(ha:0<a)(f:ℝ→ℝ):
    (∫s,f s ∂ray)=∫s,(a/s^2)*f (a/s) ∂ray:=by
  have H:=integral_image_eq_integral_abs_deriv_smul (s:=Ioi (0:ℝ)) (f:=fun t:ℝ=>a/t)
    measurableSet_Ioi (fun t ht=>(reciprocal_jet a ht).hasDerivWithinAt) (reciprocal_inj a ha) f
  rw [reciprocal_image a ha] at H
  change (∫s,f s ∂ray)=∫s,(a/s^2)*f (a/s) ∂ray
  rw [H]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
  rw [smul_eq_mul,abs_of_nonpos (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg s))]
  ring

theorem actual_small_reciprocal(a:ℝ)(ha:0<a)(f:ℝ→ℝ):
    (∫s in Ioi a,f s)=∫s in Ioo 0 1,(a/s^2)*f (a/s):=by
  have H:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo (0:ℝ) 1) (f:=fun t:ℝ=>a/t)
    measurableSet_Ioo (fun t ht=>(reciprocal_jet a ht.1).hasDerivWithinAt) ((reciprocal_inj a ha).mono Ioo_subset_Ioi_self) f
  rw [reciprocal_small_image a ha] at H
  rw [H]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
  rw [smul_eq_mul,abs_of_nonpos (by have S:0<s:=hs.1;exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg s))]
  ring

theorem actual_Bessel_reciprocal(a:ℝ)(ha:0<a):moment 0 a=a*moment 2 a:=by
  unfold moment
  rw [actual_reciprocal a ha (density 0 a),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
  have S:0<s:=hs
  have Q:a/(a/s)=s:=by field_simp [ha.ne',S.ne']
  unfold density
  rw [Q,pow_zero,div_one]
  rw [show -(a/s)-s= -s-a/s by ring]
  ring
#print axioms actual_reciprocal
#print axioms actual_small_reciprocal
#print axioms actual_Bessel_reciprocal
end AdS5CFT4.Protected.BoundaryPhoton
