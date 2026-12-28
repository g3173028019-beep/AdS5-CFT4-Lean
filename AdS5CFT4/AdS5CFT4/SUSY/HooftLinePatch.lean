import AdS5CFT4.SUSY.HooftLineSphereChart
import AdS5CFT4.SUSY.TwistSpatialKK
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! Genuine two-patch Dirac monopole of integer charge p=2q.
For D=∂−iA we use A_N=p u dφ and A_S=p(u−1)dφ and section
transition f_N=exp(i p φ) f_S. Actual curvature and flux,
period, and covariant derivative are checked (no chosen
monopole spectrum appears here). -/
noncomputable section
open Real Complex MeasureTheory
namespace AdS5CFT4.SUSY.HooftLine
def north(p:ℤ)(u:ℝ):ℝ:=(p:ℝ)*u
def south(p:ℤ)(u:ℝ):ℝ:=(p:ℝ)*(u-1)
def phase(p:ℤ)(φ:ℝ):ℂ:=AdS5CFT4.SUSY.SpatialTwist.waveKK p 0 φ
theorem north_curvature(p:ℤ)(u:ℝ):HasDerivAt (north p) (p:ℝ) u:=by
 unfold north;simpa using (hasDerivAt_id u).const_mul (p:ℝ)
theorem south_curvature(p:ℤ)(u:ℝ):HasDerivAt (south p) (p:ℝ) u:=by
 unfold south;simpa using ((hasDerivAt_id u).sub_const 1).const_mul (p:ℝ)
lemma patch_difference(p:ℤ)(u:ℝ):north p u-south p u=p:=by unfold north south;ring
theorem actual_flux(p:ℤ):
 (∫u in (0:ℝ)..1,∫φ in (0:ℝ)..(2*π),deriv (north p) u)=2*π*(p:ℝ):=by
 simp_rw [(north_curvature p _).deriv]
 simp [intervalIntegral.integral_const,smul_eq_mul]
lemma phase_read(p:ℤ)(φ:ℝ):phase p φ=Complex.exp (Complex.I*(p:ℂ)*(φ:ℂ)):=by
 simp [phase,AdS5CFT4.SUSY.SpatialTwist.waveKK]
theorem phase_periodic(p:ℤ)(φ:ℝ):phase p (φ+2*π)=phase p φ:=
 AdS5CFT4.SUSY.SpatialTwist.periodic p φ
theorem phase_derivative(p:ℤ)(φ:ℝ):
 HasDerivAt (phase p) (Complex.I*(p:ℂ)*phase p φ) φ:=by
 unfold phase
 simpa only [Complex.ofReal_zero,add_zero] using AdS5CFT4.SUSY.SpatialTwist.literal_derivative p 0 φ
lemma phase_add(p m:ℤ)(φ:ℝ):phase (p+m) φ=phase p φ*phase m φ:=by
 rw [phase_read,phase_read,phase_read]
 push_cast
 rw [show Complex.I*((p:ℂ)+(m:ℂ))*(φ:ℂ)=
   Complex.I*(p:ℂ)*(φ:ℂ)+Complex.I*(m:ℂ)*(φ:ℂ) by ring,Complex.exp_add]
theorem patch_transition(p m:ℤ)(φ:ℝ):phase m φ=phase p φ*phase (m-p) φ:=by
 rw [←phase_add];congr 1;omega
def covφ(A:ℝ)(f:ℝ→ℂ)(φ:ℝ):ℂ:=deriv f φ-Complex.I*(A:ℂ)*f φ
theorem actual_patch_covariance(p:ℤ)(u φ:ℝ)(f:ℝ→ℂ)(df:ℂ)(D:HasDerivAt f df φ):
 covφ (north p u) (fun x=>phase p x*f x) φ=
 phase p φ*covφ (south p u) f φ:=by
 unfold covφ north south
 have H:HasDerivAt (fun x=>phase p x*f x) (Complex.I*(p:ℂ)*phase p φ*f φ+phase p φ*df) φ:=(phase_derivative p φ).mul D
 rw [H.deriv,D.deriv]
 push_cast;ring
theorem actual_fourier(A:ℝ)(m:ℤ)(φ:ℝ):
 covφ A (phase m) φ=Complex.I*((m:ℂ)-(A:ℂ))*phase m φ:=by
 rw [covφ,(phase_derivative m φ).deriv];ring
theorem actual_fourier_square(A:ℝ)(m:ℤ)(φ:ℝ):
 covφ A (covφ A (phase m)) φ= -((m:ℂ)-(A:ℂ))^2*phase m φ:=by
 have E:covφ A (phase m)=fun t=>Complex.I*((m:ℂ)-(A:ℂ))*phase m t:=funext (actual_fourier A m)
 rw [E,covφ,((phase_derivative m φ).const_mul _).deriv]
 calc
  _=Complex.I*Complex.I*((m:ℂ)-(A:ℂ))^2*phase m φ:=by ring
  _=_:=by rw [Complex.I_mul_I,neg_one_mul]
#print axioms north_curvature
#print axioms actual_flux
#print axioms patch_transition
#print axioms actual_patch_covariance
#print axioms actual_fourier_square
end AdS5CFT4.SUSY.HooftLine
