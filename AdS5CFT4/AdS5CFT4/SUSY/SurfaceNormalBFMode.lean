import AdS5CFT4.SUSY.SurfaceNormalRWeight
import AdS5CFT4.Moduli.BFMixedFlux
/-! Genuine selected n=0 AdS3 BF scalar with arbitrary positive
Euclidean two-dimensional momentum p. Reuse the rigorously
convergent real cosh Bessel K0 integral, exact derivatives and
UV remainder from the previous independent AdS5 BF math;
the actual AdS3 radial weight and z rather than z² prefactor
are essential and derived here. No claim about arbitrary
Lorentzian spectral prescription or interacting CFT. -/
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace AdS5CFT4.SUSY.SurfaceNormal
open AdS5CFT4.Moduli.BFMixed (K0 Kmoment K0_first measured_moment_derivative
 actual_Bessel_relation responseCoefficient)
def BFwave(p z:ℝ):ℝ:=z*K0 (p*z)
def BFflux(p z:ℝ):ℝ:=K0 (p*z)/z-p*Kmoment 1 (p*z)
lemma wave_jet {p z:ℝ}(pp:0<p)(zp:0<z):
 HasDerivAt (BFwave p) (K0 (p*z)-p*z*Kmoment 1 (p*z)) z:=by
 unfold BFwave
 apply ((hasDerivAt_id' z).fun_mul ((K0_first (mul_pos pp zp)).comp z ((hasDerivAt_id' z).const_mul p))).congr_deriv
 simp only [id_eq,one_mul,Function.comp_apply];ring
lemma actual_weighted_flux {p z:ℝ}(pp:0<p)(zp:0<z):
 Real.sqrt (-(ads3 z).det)*inv3 z 2 2*deriv (BFwave p) z=BFflux p z:=by
 rw [weight_read zp,(wave_jet pp zp).deriv,BFflux]
 field_simp [zp.ne'] <;>ring
lemma flux_jet {p z:ℝ}(pp:0<p)(zp:0<z):
 HasDerivAt (BFflux p) (-(p*Kmoment 1 (p*z))/z-K0 (p*z)/z^2+p^2*Kmoment 2 (p*z)) z:=by
 unfold BFflux
 have P:HasDerivAt (fun t:ℝ=>p*t) p z:=by simpa using (hasDerivAt_id' z).const_mul p
 have H:HasDerivAt (fun t=>K0 (p*t)) (-Kmoment 1 (p*z)*p) z:=
  (K0_first (mul_pos pp zp)).comp z P
 have J:HasDerivAt (fun t=>Kmoment 1 (p*t)) (-Kmoment 2 (p*z)*p) z:=
  (measured_moment_derivative 1 (mul_pos pp zp)).comp z P
 apply ((H.fun_div (hasDerivAt_id' z) zp.ne').fun_sub (J.const_mul p)).congr_deriv
 field_simp [zp.ne'] <;>ring
theorem actual_BF_ODE {p z:ℝ}(pp:0<p)(zp:0<z):
 z^3*deriv (BFflux p) z-massSq 0*BFwave p z-p^2*z^2*BFwave p z=0:=by
 rw [(flux_jet pp zp).deriv,BFwave]
 norm_num [massSq]
 have E:=actual_Bessel_relation (mul_pos pp zp)
 rw [E]
 field_simp [zp.ne'] <;>ring

def normalSource(p μ z:ℝ):ℝ:=BFwave p z/(z*(-log (μ*z)))
def normalResponse(p μ z:ℝ):ℝ:=BFwave p z/z+log (μ*z)
theorem actual_BF_read {p μ:ℝ}(pp:0<p)(mp:0<μ):
 Tendsto (normalSource p μ) (𝓝[>] 0) (𝓝 1) ∧
 Tendsto (normalResponse p μ) (𝓝[>] 0) (𝓝 (responseCoefficient p μ)):=by
 constructor
 · apply (AdS5CFT4.Moduli.BFMixed.measured_source pp mp).congr'
   filter_upwards [self_mem_nhdsWithin] with z hz
   unfold normalSource BFwave AdS5CFT4.Moduli.BFMixed.sourceRead AdS5CFT4.Moduli.BFMixed.BFmode
   have Z:z≠0:=(mem_Ioi.mp hz).ne'
   by_cases h:log (μ*z)=0
   · simp [h]
   · field_simp [Z,h] <;>ring
 · apply (AdS5CFT4.Moduli.BFMixed.measured_response pp mp).congr'
   filter_upwards [self_mem_nhdsWithin] with z hz
   unfold normalResponse BFwave AdS5CFT4.Moduli.BFMixed.responseRead AdS5CFT4.Moduli.BFMixed.BFmode
   field_simp [(mem_Ioi.mp hz).ne']
theorem actual_radial_norm {p:ℝ}(pp:0<p):
 IntegrableOn (fun z=>BFwave p z^2/z) (Ioi 0) ∧
 (∫z in Ioi (0:ℝ),BFwave p z^2/z)=1/(2*p^2):=by
 have H:=AdS5CFT4.Moduli.BFMixed.exact_scaled_K0_norm pp
 have E:EqOn (fun z=>z*K0 (p*z)^2) (fun z=>BFwave p z^2/z) (Ioi 0):=by
  intro z hz
  unfold BFwave
  field_simp [(mem_Ioi.mp hz).ne'] <;>ring
 exact ⟨IntegrableOn.congr_fun H.1 E measurableSet_Ioi,
  (setIntegral_congr_fun measurableSet_Ioi E).symm.trans H.2⟩
#print axioms actual_weighted_flux
#print axioms actual_BF_ODE
#print axioms actual_BF_read
#print axioms actual_radial_norm
end AdS5CFT4.SUSY.SurfaceNormal
