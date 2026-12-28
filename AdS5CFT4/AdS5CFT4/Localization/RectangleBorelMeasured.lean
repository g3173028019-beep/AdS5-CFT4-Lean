import AdS5CFT4.Localization.RectangleBorelIBP
/-! The actual convergent full-line integral of the verified Gaussian
primitive derivative is zero by both verified cocompact limits. -/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open InstantonRectangle
theorem primitive_zero(a:ℝ){x:ℝ}(X0:0 < x):
    (∫u:ℝ,(e x u*R a u-e x u*(x*g1 a u+x^2*g2 a u)))=0:=by
  let f:=hPr a x
  let df:=fun u:ℝ↦e x u*R a u-e x u*(x*g1 a u+x^2*g2 a u)
  have H:Integrable df:= (R_int a X0).sub (raw_int a X0)
  have F:Tendsto f (cocompact ℝ) (𝓝 0):=hPr_lim a X0
  have B:Tendsto f atBot (𝓝 0):=F.mono_left atBot_le_cocompact
  have T:Tendsto f atTop (𝓝 0):=F.mono_left atTop_le_cocompact
  have D(u:ℝ):HasDerivAt f (df u) u:=by
    apply (hPr_D a x u).congr_deriv
    unfold df;ring
  exact (integral_of_hasDerivAt_of_tendsto (f:=f) (f':=df) D H B T).trans (sub_self _)

theorem rational_density(a:ℝ){x:ℝ}(X0:0 < x):
    (∫u:ℝ,e x u*(x*g1 a u+x^2*g2 a u))=∫u:ℝ,e x u*R a u:=by
  have H:=primitive_zero a X0
  rw [integral_sub (R_int a X0) (raw_int a X0)] at H
  exact (sub_eq_zero.mp H).symm

theorem amplitude_borel(p q Y:ℝ)(P:0<p)(Q:0<q)(Y0:0<Y):
    amplitude p q Y=pref Y*∫u:ℝ,e (X p q Y) u*R (a p q) u:=by
  rw [amplitude_scaled p q Y P Q Y0]
  unfold raw
  rw [rational_density (a p q) (by unfold X;positivity:0<X p q Y)]
#print axioms primitive_zero
#print axioms amplitude_borel
end AdS5CFT4.Localization.RectangleBorel
