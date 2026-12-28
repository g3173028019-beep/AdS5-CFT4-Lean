import AdS5CFT4.Gauge.MarginalFGMetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Genuine radial derivatives of the massless scalar FG log jet.
For positive z, φ=s+a z²+z⁴(b+ell log z). The local density is
v=1+v₂z² to the orders determining the log divergence. Its
radial flux is z⁻³v φ_z in five dimensions (unit common L³).
No differentiation of an unqualified asymptotic O symbol. -/
noncomputable section
namespace AdS5CFT4.Gauge.MarginalFG
open Real Filter Set
open scoped Topology
def profile(s a b ell z:ℝ):ℝ:=s+a*z^2+z^4*(b+ell*log z)
def radialD(a b ell z:ℝ):ℝ:=2*a*z+z^3*(4*b+ell+4*ell*log z)
theorem actual_profile_jet {z:ℝ}(zp:0<z)(s a b ell:ℝ):
    HasDerivAt (profile s a b ell) (radialD a b ell z) z:=by
  have L:HasDerivAt (fun x=>b+ell*log x) (ell/z) z:=by
    simpa [div_eq_mul_inv] using (((hasDerivAt_log zp.ne').const_mul ell).const_add b)
  unfold profile radialD
  apply ((((hasDerivAt_pow 2 z).const_mul a).const_add s).add ((hasDerivAt_pow 4 z).mul L)).congr_deriv
  norm_num
  field_simp [zp.ne']
  <;>ring
def flux(a b ell v z:ℝ):ℝ:=(1+v*z^2)*deriv (profile 0 a b ell) z/z^3
def fluxD(a b ell v z:ℝ):ℝ:= -4*a/z^3+4*ell/z+2*v*z*(4*b+3*ell+4*ell*log z)
theorem true_flux_form {z:ℝ}(zp:0<z)(a b ell v:ℝ):
    flux a b ell v z=2*a/z^2+(4*b+ell+4*ell*log z)+2*a*v+
      v*z^2*(4*b+ell+4*ell*log z):=by
  unfold flux
  rw [(actual_profile_jet zp 0 a b ell).deriv]
  unfold radialD
  field_simp [zp.ne'];ring
theorem actual_flux_jet {z:ℝ}(zp:0<z)(a b ell v:ℝ):
    HasDerivAt (flux a b ell v) (fluxD a b ell v z) z:=by
  have E:(flux a b ell v)=ᶠ[𝓝 z](fun t=>2*a/t^2+(4*b+ell+4*ell*log t)+2*a*v+
      v*t^2*(4*b+ell+4*ell*log t)):=
    (eventually_gt_nhds zp).mono (fun t tp=>true_flux_form tp a b ell v)
  have D:HasDerivAt (fun t=>2*a/t^2) (-4*a/z^3) z:=by
    apply ((hasDerivAt_const z (2*a)).div (hasDerivAt_pow 2 z) (pow_ne_zero _ zp.ne')).congr_deriv
    norm_num;field_simp [zp.ne'];ring
  have L:HasDerivAt (fun t=>4*b+ell+4*ell*log t) (4*ell/z) z:=by
    simpa [div_eq_mul_inv] using (((hasDerivAt_log zp.ne').const_mul (4*ell)).const_add (4*b+ell))
  have Q:=(((D.add L).add_const (2*a*v)).add (((hasDerivAt_pow 2 z).const_mul v).mul L))
  apply (Q.congr_of_eventuallyEq E).congr_deriv
  unfold fluxD
  norm_num
  field_simp [zp.ne']
  <;>ring
theorem z2_log_zero:Tendsto (fun z:ℝ=>z^2*log z) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have L:=tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<2 by norm_num)
  simpa only [Real.rpow_two,mul_comm] using L
theorem zlog_zero:Tendsto (fun z:ℝ=>z*log z) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have L:=tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
  simpa only [rpow_one,mul_comm] using L
theorem actual_subleading_radial(a b ell v:ℝ):
    Tendsto (fun z=>z*(deriv (flux a b ell v) z+4*a/z^3)) (𝓝[>] (0:ℝ)) (𝓝 (4*ell)):=by
  have Z:Tendsto (fun z:ℝ=>z^2) (𝓝[>] 0) (𝓝 0):=by
    simpa using ((tendsto_id : Tendsto (fun z:ℝ=>z) (𝓝 0) (𝓝 0)).pow 2).mono_left nhdsWithin_le_nhds
  have T:=(((Z.const_mul (2*v*(4*b+3*ell))).add (z2_log_zero.const_mul (8*v*ell))).const_add (4*ell))
  simp only [mul_zero,add_zero] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  rw [(actual_flux_jet zp0 a b ell v).deriv]
  unfold fluxD
  field_simp [zp0.ne']
  <;>ring
/-- Actual first two radial orders, with only a controlled
angular/remaining-geometry asymptotic input. If a genuine KG
has zero residual and the remainder after the displayed first
two coefficients tends to zero at subleading scale, its coefficients
are forced; e.g. no differentiating the omitted metric terms. -/
theorem actual_massless_log_coefficients (a b ell v D0 D2:ℝ)(rem:ℝ→ℝ)
    (R:Tendsto rem (𝓝[>] (0:ℝ)) (𝓝 0))
    (eq:∀ᶠ z:ℝ in 𝓝[>] 0,
       z*(deriv (flux a b ell v) z)+D0/z^2+D2+rem z=0):
    a=D0/4∧ell= -D2/4:=by
  have L:=actual_subleading_radial a b ell v
  have Z:Tendsto (fun z:ℝ=>z^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using ((tendsto_id : Tendsto (fun z:ℝ=>z) (𝓝 0) (𝓝 0)).pow 2).mono_left nhdsWithin_le_nhds
  have E:Tendsto (fun z=>z^2*(z*(deriv (flux a b ell v) z+4*a/z^3)+D2+rem z)+(D0-4*a))
      (𝓝[>] (0:ℝ)) (𝓝 (D0-4*a)):=by
    simpa using (Z.mul ((L.add_const D2).add R)).add_const (D0-4*a)
  have Eq0:Tendsto (fun z=>z^2*(z*(deriv (flux a b ell v) z+4*a/z^3)+D2+rem z)+(D0-4*a))
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eq,self_mem_nhdsWithin] with z h zp
    have zp0:0<z:=zp
    field_simp [zp0.ne'] at h ⊢
    linear_combination -h
  have A0:=tendsto_nhds_unique E Eq0
  have Q:Tendsto (fun z=>z*(deriv (flux a b ell v) z+4*a/z^3)+D2+rem z)
      (𝓝[>] (0:ℝ)) (𝓝 (4*ell+D2)):=by simpa using (L.add_const D2).add R
  have Q0:Tendsto (fun z=>z*(deriv (flux a b ell v) z+4*a/z^3)+D2+rem z)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eq,self_mem_nhdsWithin] with z h zp
    have zp0:0<z:=zp
    have A1:D0=4*a:=by linarith
    rw [A1] at h
    field_simp [zp0.ne'] at h ⊢
    linear_combination -h
  exact ⟨by linarith,by linarith [tendsto_nhds_unique Q Q0]⟩
#print axioms actual_flux_jet
#print axioms actual_subleading_radial
#print axioms actual_massless_log_coefficients
end AdS5CFT4.Gauge.MarginalFG
