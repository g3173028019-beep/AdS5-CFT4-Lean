import AdS5CFT4.Protected.SplitHarmonicEndpoints
import AdS5CFT4.Protected.TenGreenRadialFlux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Independent original scalar H⁵ radial Green function:
the literal hyperbolic derivative and weighted radial flux,
normalized by the true S⁴ source-sphere area. Boundary
asymptotic coefficient is read from the same expression;
the split normalization is not fitted to the convolution. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Set Filter MeasureTheory
open scoped Topology

def gNumer(a:ℂ)(u:ℝ):ℂ:=Complex.exp (-a*(u:ℂ))*(a*(Real.sinh u:ℂ)+(Real.cosh u:ℂ))
def gNumerPrime(a:ℂ)(u:ℝ):ℂ:=(1-a^2)*(Real.sinh u:ℂ)*Complex.exp (-a*(u:ℂ))
def gNumerSecond(a:ℂ)(u:ℝ):ℂ:=(1-a^2)*((Real.cosh u:ℂ)-a*(Real.sinh u:ℂ))*Complex.exp (-a*(u:ℂ))
lemma gExp_jet(a:ℂ)(u:ℝ):HasDerivAt (fun x:ℝ=>Complex.exp (-a*(x:ℂ))) (-a*Complex.exp (-a*(u:ℂ))) u:=by
  have H:=(((hasDerivAt_id' u).ofReal_comp).const_mul (-a)).cexp
  convert H using 1 <;> simp [mul_comm]
lemma gNumer_jet(a:ℂ)(u:ℝ):HasDerivAt (gNumer a) (gNumerPrime a u) u:=by
  have H:=(gExp_jet a u).mul (((Real.hasDerivAt_sinh u).ofReal_comp.const_mul a).add (Real.hasDerivAt_cosh u).ofReal_comp)
  convert H using 1
  · rfl
  · unfold gNumerPrime;simp only [Pi.add_apply];ring
lemma gNumer_prime_jet(a:ℂ)(u:ℝ):HasDerivAt (gNumerPrime a) (gNumerSecond a u) u:=by
  have H:=((Real.hasDerivAt_sinh u).ofReal_comp.const_mul (1-a^2)).mul (gExp_jet a u)
  convert H using 1
  · rfl
  · unfold gNumerSecond;ring
def gFlux(a:ℂ)(u:ℝ):ℂ:=((Real.sinh u:ℂ)*gNumerPrime a u-3*(Real.cosh u:ℂ)*gNumer a u)/(8*(π:ℂ)^2)
lemma radialGreen_jet(a:ℂ)(u:ℝ)(hu:0<u):
    HasDerivAt (radialGreen a) (gFlux a u/(Real.sinh u:ℂ)^4) u:=by
  have S:(Real.sinh u:ℂ)≠0:=by exact_mod_cast (Real.sinh_pos_iff.mpr hu).ne'
  have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have H:=(gNumer_jet a u).div (((Real.hasDerivAt_sinh u).ofReal_comp.pow 3).const_mul (8*(π:ℂ)^2)) (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ P)) (pow_ne_zero _ S))
  convert H using 1
  · rfl
  · unfold gFlux
    norm_num [Pi.pow_apply]
    field_simp [S,P] <;> ring
theorem weighted_source_flux(a:ℂ)(u:ℝ)(hu:0<u):
    (Real.sinh u:ℂ)^4*deriv (radialGreen a) u=gFlux a u:=by
  rw [(radialGreen_jet a u hu).deriv]
  have S:(Real.sinh u:ℂ)≠0:=by exact_mod_cast (Real.sinh_pos_iff.mpr hu).ne'
  field_simp [S]
lemma gFlux_jet(a:ℂ)(u:ℝ)(hu:0<u):
    HasDerivAt (gFlux a) ((a^2-4)*(Real.sinh u:ℂ)^4*radialGreen a u) u:=by
  have H:=(((Real.hasDerivAt_sinh u).ofReal_comp.mul (gNumer_prime_jet a u)).sub
    (((Real.hasDerivAt_cosh u).ofReal_comp.const_mul 3).mul (gNumer_jet a u))).div_const (8*(π:ℂ)^2)
  convert H using 1
  · rfl
  · unfold gNumer gNumerPrime gNumerSecond radialGreen
    have S:(Real.sinh u:ℂ)≠0:=by exact_mod_cast (Real.sinh_pos_iff.mpr hu).ne'
    have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    field_simp [P,S]
    ring
theorem physical_radial_Green_ODE(a:ℂ)(u:ℝ)(hu:0<u):
    deriv (fun x=>(Real.sinh x:ℂ)^4*deriv (radialGreen a) x) u=
      (a^2-4)*(Real.sinh u:ℂ)^4*radialGreen a u:=by
  have E:(fun x=>(Real.sinh x:ℂ)^4*deriv (radialGreen a) x)=ᶠ[𝓝 u] gFlux a:=by
    filter_upwards [Ioi_mem_nhds hu] with x hx using weighted_source_flux a x hx
  rw [E.deriv_eq,(gFlux_jet a u hu).deriv]
lemma sphere4_area:(volume:Measure (EuclideanSpace ℝ (Fin 5))).toSphere.real univ=8*π^2/3:=
  AdS5CFT4.Protected.TenGreen.Radial.measured_area
theorem true_green_flux_limit(a:ℂ):
    Tendsto (fun u:ℝ=>(Real.sinh u:ℂ)^4*deriv (radialGreen a) u)
      (𝓝[>] 0) (𝓝 (-(3:ℂ)/(8*(π:ℂ)^2))) :=by
  have C:Continuous (gFlux a):=by unfold gFlux gNumer gNumerPrime;fun_prop
  have H:=C.continuousAt (x:=0) |>.tendsto |>.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have E:gFlux a 0=-(3:ℂ)/(8*(π:ℂ)^2):=by simp [gFlux,gNumer,gNumerPrime]
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (weighted_source_flux a u hu).symm
theorem unit_source_flux(a:ℂ):
    Tendsto (fun u:ℝ=>((volume:Measure (EuclideanSpace ℝ (Fin 5))).toSphere.real univ:ℂ)*
      ((Real.sinh u:ℂ)^4*deriv (radialGreen a) u)) (𝓝[>] 0) (𝓝 (-1:ℂ)):=by
  have H:=(true_green_flux_limit a).const_mul (((volume:Measure (EuclideanSpace ℝ (Fin 5))).toSphere.real univ:ℝ):ℂ)
  have E:(((volume:Measure (EuclideanSpace ℝ (Fin 5))).toSphere.real univ:ℝ):ℂ)*
      (-(3:ℂ)/(8*(π:ℂ)^2))=-1:=by
    rw [sphere4_area]
    push_cast
    field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero] <;> ring
  rwa [E] at H
#print axioms physical_radial_Green_ODE
#print axioms unit_source_flux
end AdS5CFT4.Protected.SplitH
