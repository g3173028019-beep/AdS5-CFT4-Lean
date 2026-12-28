import AdS5CFT4.Perturbative.GKPLameModes
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Actual closed finite-modulus folded radial profile in
global AdS₃. Reconstruct sinhρ, coshρ from the measured
Jacobi orbit with exact half-period and physical conformal
period 2π. Derive the original Virasoro and radial EOM
instead of assuming the Lamé potential. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set
open scoped Topology

def d0(p:Modulus):ℝ:=sqrt (1-p.k^2)
def omega(p:Modulus):ℝ:=halfPeriod p/π
def kappa(p:Modulus):ℝ:=p.k*omega p
def sh(p:Modulus)(σ:ℝ):ℝ:=p.k*cn p (omega p*σ)/d0 p
def ch(p:Modulus)(σ:ℝ):ℝ:=dn p (omega p*σ)/d0 p
def rho(p:Modulus)(σ:ℝ):ℝ:=arsinh (sh p σ)
def radialVelocity(p:Modulus)(σ:ℝ):ℝ:= -kappa p*sn p (omega p*σ)

theorem d0_pos(p:Modulus):0<d0 p:=sqrt_pos.mpr (by nlinarith [p.ltSq])
theorem d0_sq(p:Modulus):d0 p^2=1-p.k^2:=sq_sqrt (by nlinarith [p.ltSq])
theorem omega_pos(p:Modulus):0<omega p:=div_pos (half_period_pos p) pi_pos
theorem kappa_pos(p:Modulus):0<kappa p:=mul_pos p.pos (omega_pos p)
theorem ch_pos(p:Modulus)(σ:ℝ):0<ch p σ:=div_pos (dn_pos p _) (d0_pos p)

theorem hyperbolic_square(p:Modulus)(σ:ℝ):ch p σ^2-sh p σ^2=1:=by
  unfold ch sh
  field_simp [(d0_pos p).ne']
  rw [d0_sq]
  nlinarith [dn_sq p (omega p*σ),congrArg (fun x:ℝ=>p.k^2*x) (sn_cn_sq p (omega p*σ))]
theorem actual_sinh(p:Modulus)(σ:ℝ):sinh (rho p σ)=sh p σ:=sinh_arsinh _
theorem actual_cosh(p:Modulus)(σ:ℝ):cosh (rho p σ)=ch p σ:=by
  unfold rho
  rw [Real.cosh_arsinh]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (ch_pos p σ).le).2
  linarith [hyperbolic_square p σ]

theorem sh_jet(p:Modulus)(σ:ℝ):HasDerivAt (sh p) (radialVelocity p σ*ch p σ) σ:=by
  have J:=((cn_jet p (omega p*σ)).comp σ ((hasDerivAt_id' σ).const_mul (omega p))).const_mul p.k |>.div_const (d0 p)
  convert J using 1
  · funext x;rfl
  · unfold radialVelocity kappa ch
    ring
theorem ch_jet(p:Modulus)(σ:ℝ):HasDerivAt (ch p) (radialVelocity p σ*sh p σ) σ:=by
  have J:=((dn_jet p (omega p*σ)).comp σ ((hasDerivAt_id' σ).const_mul (omega p))).div_const (d0 p)
  convert J using 1
  · funext x;rfl
  · unfold radialVelocity kappa sh
    ring

theorem actual_rho_jet(p:Modulus)(σ:ℝ):HasDerivAt (rho p) (radialVelocity p σ) σ:=by
  have J:=(Real.hasDerivAt_arsinh (sh p σ)).comp σ (sh_jet p σ)
  convert J using 1
  · rfl
  · have E:sqrt (1+sh p σ^2)=ch p σ:=by
      apply (sqrt_eq_iff_eq_sq (by positivity) (ch_pos p σ).le).2
      linarith [hyperbolic_square p σ]
    rw [E]
    field_simp [(ch_pos p σ).ne']

theorem radial_constraint(p:Modulus)(σ:ℝ):
    radialVelocity p σ^2=kappa p^2-(omega p^2-kappa p^2)*sh p σ^2:=by
  unfold radialVelocity kappa sh
  field_simp [(d0_pos p).ne']
  rw [d0_sq]
  nlinarith [congrArg (fun x:ℝ=>p.k^2*omega p^2*(1-p.k^2)*x) (sn_cn_sq p (omega p*σ))]

theorem actual_radial_EOM(p:Modulus)(σ:ℝ):
    HasDerivAt (radialVelocity p) ((kappa p^2-omega p^2)*sh p σ*ch p σ) σ:=by
  have J:=((sn_jet p (omega p*σ)).comp σ ((hasDerivAt_id' σ).const_mul (omega p))).const_mul (-(kappa p))
  convert J using 1
  · rfl
  · unfold kappa sh ch
    field_simp [(d0_pos p).ne']
    rw [d0_sq]
    ring

theorem x_step(p:Modulus)(σ:ℝ):omega p*(σ+2*π)=omega p*σ+2*halfPeriod p:=by
  unfold omega
  field_simp [pi_ne_zero]
  <;> ring
theorem actual_folded_period(p:Modulus)(σ:ℝ):rho p (σ+2*π)=rho p σ:=by
  unfold rho sh
  rw [x_step,cn_periodic_full]

theorem folded_virasoro(p:Modulus)(σ:ℝ):kappa p^2*ch p σ^2-omega p^2*sh p σ^2=radialVelocity p σ^2:=by
  nlinarith [radial_constraint p σ,congrArg (fun x:ℝ=>kappa p^2*x) (hyperbolic_square p σ)]
theorem transverse_mass(p:Modulus)(σ:ℝ):2*radialVelocity p σ^2=omega p^2*potential p (omega p*σ):=by
  unfold radialVelocity kappa potential
  ring

#print axioms actual_rho_jet
#print axioms actual_radial_EOM
#print axioms actual_folded_period
#print axioms folded_virasoro
end AdS5CFT4.Perturbative.GKP.Lame
