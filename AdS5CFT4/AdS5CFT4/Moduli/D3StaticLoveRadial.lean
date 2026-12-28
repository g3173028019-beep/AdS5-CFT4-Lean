import AdS5CFT4.Moduli.D3StaticLoveGeometry
import AdS5CFT4.Moduli.D3StaticLovePolynomial
/-! Actual coordinate chain rule from the full D3 radial flux to
the ordinary shifted Legendre equation. The field is static,
zero brane momentum, angular mode ℓ=4n on the round S5. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Polynomial Real Complex Filter Set
open scoped Topology

def z(B r:ℝ):ℝ:=r^4/B-1
theorem z_jet(B r:ℝ):HasDerivAt (z B) (4*r^3/B) r:=by
  exact ((hasDerivAt_pow 4 r).div_const B).sub_const 1

theorem z_flux_factor {B r:ℝ}(bp:0<B):
    p B r*(4*r^3/B)=4*B*z B r*(z B r+1):=by
  unfold p z
  field_simp [bp.ne']
  ring

def staticMode(n:ℕ)(B r:ℝ):ℝ:=(poly n).eval (z B r)
def modeSlope(n:ℕ)(B r:ℝ):ℝ:=(poly n).derivative.eval (z B r)*(4*r^3/B)

theorem static_mode_jet(n:ℕ)(B r:ℝ):
    HasDerivAt (staticMode n B) (modeSlope n B r) r:=by
  exact ((poly n).hasDerivAt _).comp r (z_jet B r)

theorem mode_flux_formula(n:ℕ){B:ℝ}(bp:0<B)(r:ℝ):
    p B r*modeSlope n B r=4*B*(z B r*(z B r+1)*(poly n).derivative.eval (z B r)):=by
  unfold modeSlope
  rw [show p B r*((poly n).derivative.eval (z B r)*(4*r^3/B))=
    (p B r*(4*r^3/B))*((poly n).derivative.eval (z B r)) by ring,z_flux_factor bp]
  ring

theorem actual_mode_flux_jet(n:ℕ){B:ℝ}(bp:0<B)(r:ℝ):
    HasDerivAt (fun r=>p B r*modeSlope n B r)
      (16*r^3*((n:ℝ)*(n+1))*staticMode n B r) r:=by
  rw [show (fun r=>p B r*modeSlope n B r)=
    (fun r=>4*B*(z B r*(z B r+1)*(poly n).derivative.eval (z B r))) from
      funext (mode_flux_formula n bp)]
  have A:=z_jet B r
  have P:=((poly n).derivative.hasDerivAt (z B r)).comp r A
  apply (((A.mul (A.add_const 1)).mul P).const_mul (4*B)).congr_deriv
  have E:=evaluated_equation n (z B r)
  unfold staticMode
  simp only [Function.comp_apply, Pi.mul_apply]
  field_simp [bp.ne']
  linear_combination (16*r^3)*E

theorem actual_mode_residual(n:ℕ){B:ℝ}(bp:0<B)(r:ℝ):
    residual (4*n) B (fun r=>(staticMode n B r:ℂ)) r=0:=by
  have slopeEq:deriv (fun r=>(staticMode n B r:ℂ))=fun r=>(modeSlope n B r:ℂ):=
    funext fun r=>(static_mode_jet n B r).ofReal_comp.deriv
  unfold residual
  rw [slopeEq,show (fun R=>(p B R:ℂ)*(modeSlope n B R:ℂ))=
    (fun R=>((p B R*modeSlope n B R:ℝ):ℂ)) by funext R;push_cast;rfl]
  rw [(actual_mode_flux_jet n bp r).ofReal_comp.deriv]
  push_cast
  ring

theorem horizon_normal(n:ℕ){h:ℝ}(hp:0<h):staticMode n (h^4) h=1:=by
  unfold staticMode z
  rw [div_self (pow_ne_zero _ hp.ne'),sub_self,poly_zero]

theorem actual_exterior_positive(n:ℕ){h r:ℝ}(hp:0<h)(hr:h≤r):0<staticMode n (h^4) r:=by
  apply true_poly_positive
  unfold z
  apply sub_nonneg.mpr
  apply (le_div_iff₀ (pow_pos hp 4)).mpr
  simpa using pow_le_pow_left₀ hp.le hr 4

#print axioms actual_mode_flux_jet
#print axioms actual_mode_residual
#print axioms horizon_normal
#print axioms actual_exterior_positive
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
