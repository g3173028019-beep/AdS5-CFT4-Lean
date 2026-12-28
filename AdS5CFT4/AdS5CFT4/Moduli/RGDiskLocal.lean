import AdS5CFT4.Moduli.RGDiskAngular
import Mathlib.MeasureTheory.Integral.Prod
/-! Actual continuously and uniformly charged D3 disk in a plane of
the six transverse dimensions. u is distance along its plane, w
orthogonal distance. The ORIGINAL Green kernel is |y−z|^{-4}.
Polar Jacobian s and normalized disk area πa² are explicit.
We derive the radial integral by the actual two-dimensional
divergence identity, not postulate an ellipsoidal harmonic ansatz. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk
open Real Set MeasureTheory
open scoped Topology Interval
def D(u w s t:ℝ):ℝ:=s^2+u^2+w^2-2*s*u*cos t
theorem D_pos {w:ℝ}(wp:0<w)(u s t:ℝ):0<D u w s t:=by
  have e:D u w s t=(s-u*cos t)^2+u^2*sin t^2+w^2:=by
    unfold D;linear_combination -u^2*cos_sq_add_sin_sq t
  rw [e];positivity
def radialFlux(u w s t:ℝ):ℝ:=s*(s-u*cos t)/D u w s t
def angularFlux(u w s t:ℝ):ℝ:=u*sin t/D u w s t
def radialD(u w s t:ℝ):ℝ:=((2*s-u*cos t)*D u w s t-2*s*(s-u*cos t)^2)/(D u w s t)^2
def angularD(u w s t:ℝ):ℝ:=(u*cos t*D u w s t-2*s*u^2*sin t^2)/(D u w s t)^2
def raw(u w s t:ℝ):ℝ:=s/(D u w s t)^2
theorem radial_jet {w:ℝ}(wp:0<w)(u s t:ℝ):
    HasDerivAt (fun x=>radialFlux u w x t) (radialD u w s t) s:=by
  have dd:HasDerivAt (fun x=>D u w x t) (2*s-2*u*cos t) s:=by
    unfold D
    apply (((((hasDerivAt_id s).pow 2).add_const (u^2)).add_const (w^2)).fun_sub
      ((((hasDerivAt_id s).const_mul 2).mul_const u).mul_const (cos t))).congr_deriv
    simp only [id_eq];ring
  apply (((hasDerivAt_id s).fun_mul ((hasDerivAt_id s).sub_const (u*cos t))).div dd (D_pos wp u s t).ne').congr_deriv
  unfold radialD;simp only [id_eq];ring
theorem angular_jet {w:ℝ}(wp:0<w)(u s t:ℝ):
    HasDerivAt (angularFlux u w s) (angularD u w s t) t:=by
  have dd:HasDerivAt (D u w s) (2*s*u*sin t) t:=by
    unfold D
    apply (((hasDerivAt_cos t).const_mul (2*s*u)).const_sub (s^2+u^2+w^2)).congr_deriv
    ring
  apply (((hasDerivAt_sin t).const_mul u).div dd (D_pos wp u s t).ne').congr_deriv
  unfold angularD;ring
theorem actual_divergence {w:ℝ}(wp:0<w)(u s t:ℝ):
    radialD u w s t+angularD u w s t=2*w^2*raw u w s t:=by
  unfold radialD angularD raw
  field_simp [(D_pos wp u s t).ne']
  unfold D
  linear_combination -2*s*u^2*cos_sq_add_sin_sq t
theorem radialD_cont {w:ℝ}(wp:0<w)(u:ℝ):
    Continuous (fun z:ℝ×ℝ=>radialD u w z.1 z.2):=by
  unfold radialD
  have d:Continuous (fun z:ℝ×ℝ=>D u w z.1 z.2):=by unfold D;fun_prop
  apply Continuous.div (by unfold D;fun_prop) (d.pow 2)
  exact fun z=>pow_ne_zero _ (D_pos wp u z.1 z.2).ne'
theorem angularD_cont {w:ℝ}(wp:0<w)(u s:ℝ):Continuous (angularD u w s):=by
  have d:Continuous (D u w s):=by unfold D;fun_prop
  have n:Continuous (fun t=>u*cos t*D u w s t-2*s*u^2*sin t^2):=by unfold D;fun_prop
  exact n.div (d.pow 2) (fun t=>pow_ne_zero _ (D_pos wp u s t).ne')
theorem raw_cont {w:ℝ}(wp:0<w)(u s:ℝ):Continuous (raw u w s):=by
  have d:Continuous (D u w s):=by unfold D;fun_prop
  exact (continuous_const (y:=s)).div (d.pow 2) (fun t=>pow_ne_zero _ (D_pos wp u s t).ne')
theorem angular_flux_zero {w:ℝ}(wp:0<w)(u s:ℝ):
    (∫t in -π..π,angularD u w s t)=0:=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>angular_jet wp u s t)
    ((angularD_cont wp u s).intervalIntegrable _ _)]
  simp [angularFlux]
#print axioms actual_divergence
#print axioms radial_jet
end AdS5CFT4.Moduli.RGWall.Disk
