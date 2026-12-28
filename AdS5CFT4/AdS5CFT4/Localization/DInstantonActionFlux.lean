import AdS5CFT4.Localization.DInstantonBoundary
import AdS5CFT4.Localization.DInstantonBPS
/-! # BPS surface action density at a genuine finite product cutoff
In the axion gauge Im C₀=H⁻¹, e^{2φ} d Im C₀=−dH. Up to the supplied
common IIB action factor the oriented UV boundary density is H⁻¹z⁻³∂zH.
Use the true z derivative of the point-source solution, not its limiting
K₄ substituted at the outset. -/
open Real
noncomputable section
namespace AdS5CFT4.Localization.DInstantonActionFlux
open AdS5CFT4.Protected.Witten AdS5CFT4.Moduli DInstantonProduct DInstantonBoundary
open DInstantonLaplacian DInstantonBPS
def H (g c ρ A b z:ℝ):=g+c*z^4*profile ρ A b z
def flux (g c ρ A b z:ℝ):= 4*c*profile ρ A b z/H g c ρ A b z*(1-z*(2*z-2*b)/den A b z)
theorem Hpos {g c:ℝ} (G:0<g) (C:0≤c) (ρ A b z:ℝ):0<H g c ρ A b z := by unfold H profile;positivity
theorem geom (a x:E4) (ρ z g c:ℝ) (ν ω:FiveSphere):
    field (point a ρ ν) g c (point x z ω)=H g c ρ (A a x ρ) (ρ*cosAngle ω ν) z := by
  rw [field,chart_green];unfold H profile;ring
private theorem dden (A b z:ℝ):HasDerivAt (den A b) (2*z-2*b) z := by
  apply (((hasDerivAt_const z A).sub ((hasDerivAt_id' z).const_mul (2*b))).add ((hasDerivAt_id' z).pow 2)).congr_deriv
  norm_num;ring
private theorem dP (ρ A b z:ℝ) (Q:den A b z≠0):HasDerivAt (profile ρ A b)
  (-4*ρ^4*(2*z-2*b)/den A b z^5) z := by
  apply ((hasDerivAt_const z (ρ^4)).div ((dden A b z).pow 4) (pow_ne_zero 4 Q)).congr_deriv
  norm_num;field_simp [Q] <;>ring
theorem actual (a x:E4) (ρ z g c:ℝ) (ν ω:FiveSphere) (Z:z≠0) (Q:den (A a x ρ) (ρ*cosAngle ω ν) z≠0) :
    deriv (fun w ↦field (point a ρ ν) g c (point x w ω)) z/
       (z^3*field (point a ρ ν) g c (point x z ω))=
        flux g c ρ (A a x ρ) (ρ*cosAngle ω ν) z := by
  simp_rw [geom]
  let A':=A a x ρ
  let b:=ρ*cosAngle ω ν
  have D:=(((((hasDerivAt_id' z).pow 4).mul (dP ρ A' b z Q)).const_mul c).const_add g).deriv
  change deriv (H g c ρ A' b) z/(z^3*H g c ρ A' b z)=_
  have E:H g c ρ A' b=fun t ↦g+c*(t^4*profile ρ A' b t):=by ext t;unfold H;ring
  rw [E];erw [D];unfold flux H profile;dsimp [A',b];ring_nf
  field_simp [Z,Q] <;>ring
theorem at_zero (g c ρ A b:ℝ):
    flux g c ρ A b 0=(4*c/g)*(ρ^4/A^4) := by simp [flux,H,profile,den];ring
end AdS5CFT4.Localization.DInstantonActionFlux
#print axioms AdS5CFT4.Localization.DInstantonActionFlux.actual
