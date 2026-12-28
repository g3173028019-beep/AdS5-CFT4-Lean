import AdS5CFT4.Gauge.HTLRawTensor
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Actual complex angular integrals in the physical upper half-plane.
On the sphere u=cos θ the normalized polar measure is du/2 on [−1,1].
The retarded logarithms come from the genuine primitive; each stays on
the actual principal slit branch, not a formal ambiguous log ratio. -/
noncomputable section
namespace AdS5CFT4.Gauge.HTL
open Real Complex Set MeasureTheory Filter
open scoped Topology Interval
def av (f:ℝ→ℂ):ℂ:=(1/2:ℂ)*(∫u in (-1:ℝ)..1,f u)
def R0(ω:ℂ)(k:ℝ):ℂ:=av (fun u=>(denom ω k u)⁻¹)
def R2(ω:ℂ)(k:ℝ):ℂ:=av (fun u=>((denom ω k u)⁻¹)^2)
def logRatio(ω:ℂ)(k:ℝ):ℂ:=Complex.log (ω+k)-Complex.log (ω-k)

theorem d_slit {ω:ℂ}(p:0<ω.im)(k u:ℝ):denom ω k u∈Complex.slitPlane:=
  Or.inr (by simpa [denom] using p.ne')
theorem cden(ω:ℂ)(k:ℝ):Continuous (denom ω k):=by unfold denom;fun_prop
theorem cres {ω:ℂ}(p:0<ω.im)(k:ℝ):Continuous (fun u=>(denom ω k u)⁻¹):=
  (cden ω k).inv₀ (denominator_nonzero p k)
theorem d_log {ω:ℂ}(p:0<ω.im){k:ℝ}(kp:0<k)(u:ℝ):
    HasDerivAt (fun x=>-(Complex.log (denom ω k x))/(k:ℂ)) (denom ω k u)⁻¹ u:=by
  have D:HasDerivAt (fun z:ℂ=>ω-(k:ℂ)*z) (-(k:ℂ)) (u:ℂ):=by
    convert ((hasDerivAt_const (u:ℂ) ω).sub ((hasDerivAt_id (u:ℂ)).const_mul (k:ℂ))) using 1 <;>first | rfl | simp
  have L:=((Complex.hasDerivAt_log (d_slit p k u)).comp (u:ℂ) D).comp_ofReal
  apply (L.neg.div_const (k:ℂ)).congr_deriv
  field_simp [Complex.ofReal_ne_zero.mpr kp.ne',denominator_nonzero p k u] <;>ring

theorem r0_exact {ω:ℂ}(p:0<ω.im){k:ℝ}(kp:0<k):R0 ω k=logRatio ω k/(2*(k:ℂ)):=by
  unfold R0 av
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>d_log p kp u) ((cres p k).intervalIntegrable ..)]
  unfold denom logRatio
  push_cast
  ring

theorem d_inv {ω:ℂ}(p:0<ω.im){k:ℝ}(kp:0<k)(u:ℝ):
    HasDerivAt (fun x=>(denom ω k x)⁻¹/(k:ℂ)) (((denom ω k u)⁻¹)^2) u:=by
  have D:HasDerivAt (denom ω k) (-(k:ℂ)) u:=by
    convert ((hasDerivAt_const u ω).sub ((hasDerivAt_id' u).ofReal_comp.const_mul (k:ℂ))) using 1 <;>first | rfl | simp [denom]
  apply ((D.inv (denominator_nonzero p k u)).div_const (k:ℂ)).congr_deriv
  field_simp [Complex.ofReal_ne_zero.mpr kp.ne',denominator_nonzero p k u] <;>ring

theorem r2_exact {ω:ℂ}(p:0<ω.im){k:ℝ}(kp:0<k):R2 ω k=(ω^2-(k:ℂ)^2)⁻¹:=by
  have D:Continuous (fun u=>((denom ω k u)⁻¹)^2):=by convert (cres p k).pow 2 using 1 <;>simp
  unfold R2 av
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>d_inv p kp u) (D.intervalIntegrable ..)]
  have A:ω+(k:ℂ)≠0:=by simpa [denom] using denominator_nonzero p k (-1)
  have B:ω-(k:ℂ)≠0:=by simpa [denom] using denominator_nonzero p k 1
  have C:ω^2-(k:ℂ)^2=(ω+(k:ℂ))*(ω-(k:ℂ)):=by ring
  unfold denom
  push_cast
  rw [C]
  field_simp [A,B,Complex.ofReal_ne_zero.mpr kp.ne'];ring
#print axioms r0_exact
#print axioms r2_exact
end AdS5CFT4.Gauge.HTL
