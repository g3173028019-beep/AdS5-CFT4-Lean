import AdS5CFT4.Perturbative.GKPLameFolded

/-! Actual finite-modulus folded-string fermionic partners. Source
Beccaria et al. 1001.4018v3 Eqs.(3.10),(3.12),(3.28),(3.31)
supplies the rotated, κ-fixed GS quadratic mass W=ρ' and periodic
flat worldsheet boundary convention. Independently square the
literal first-order two-channel operator and derive its shifted
partner potentials from the already measured global folded profile.
This is not a derivation of the full GS action or entire determinant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set Filter MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def accel(p:Modulus)(x:ℝ):ℝ:=(kappa p^2-omega p^2)*sh p x*ch p x
def diracPlus(p:Modulus)(f:ℝ→ℝ)(x:ℝ):ℝ:=deriv f x+radialVelocity p x*f x
def diracMinus(p:Modulus)(f:ℝ→ℝ)(x:ℝ):ℝ:= -deriv f x+radialVelocity p x*f x
def fermionV(p:Modulus)(s x:ℝ):ℝ:=radialVelocity p x^2+s*accel p x

theorem W_jet(p:Modulus)(x:ℝ):HasDerivAt (radialVelocity p) (accel p x) x:=
  actual_radial_EOM p x

theorem dirac_square_plus(p:Modulus){f v w:ℝ→ℝ}
    (F:∀x,HasDerivAt f (v x) x)(V:∀x,HasDerivAt v (w x) x)(x:ℝ):
    diracPlus p (diracMinus p f) x= -w x+fermionV p 1 x*f x:=by
  have E:diracMinus p f=fun y=> -v y+radialVelocity p y*f y:=by
    funext y;unfold diracMinus;rw [(F y).deriv]
  have D:deriv (fun y=> -v y+radialVelocity p y*f y) x= -w x+(accel p x*f x+radialVelocity p x*v x):=
    ((V x).neg.add ((W_jet p x).mul (F x))).deriv
  unfold diracPlus
  rw [E,D]
  unfold fermionV
  ring

theorem dirac_square_minus(p:Modulus){f v w:ℝ→ℝ}
    (F:∀x,HasDerivAt f (v x) x)(V:∀x,HasDerivAt v (w x) x)(x:ℝ):
    diracMinus p (diracPlus p f) x= -w x+fermionV p (-1) x*f x:=by
  have E:diracPlus p f=fun y=>v y+radialVelocity p y*f y:=by
    funext y;unfold diracPlus;rw [(F y).deriv]
  have D:deriv (fun y=>v y+radialVelocity p y*f y) x=w x+(accel p x*f x+radialVelocity p x*v x):=
    ((V x).add ((W_jet p x).mul (F x))).deriv
  unfold diracMinus
  rw [E,D]
  unfold fermionV
  ring

theorem fermion_half_step(p:Modulus)(x:ℝ):omega p*(x+π)=omega p*x+halfPeriod p:=by
  unfold omega
  field_simp [pi_ne_zero] <;>ring

theorem rho_half(p:Modulus)(x:ℝ):rho p (x+π)= -rho p x:=by
  unfold rho sh
  rw [fermion_half_step,cn_antiperiod,show p.k*(-cn p (omega p*x))/d0 p= -(p.k*cn p (omega p*x)/d0 p) by ring,
    arsinh_neg]

theorem W_half(p:Modulus)(x:ℝ):radialVelocity p (x+π)= -radialVelocity p x:=by
  unfold radialVelocity
  rw [fermion_half_step,sn_antiperiod]
  ring

theorem W_full(p:Modulus)(x:ℝ):radialVelocity p (x+2*π)=radialVelocity p x:=by
  unfold radialVelocity
  rw [x_step,sn_periodic_full]

theorem accel_half(p:Modulus)(x:ℝ):accel p (x+π)= -accel p x:=by
  unfold accel sh ch
  rw [fermion_half_step,cn_antiperiod,dn_period]
  ring

theorem fermionV_partner(p:Modulus)(s x:ℝ):fermionV p s (x+π)=fermionV p (-s) x:=by
  unfold fermionV
  rw [W_half,accel_half]
  ring

theorem V_true_elliptic(p:Modulus)(s x:ℝ):fermionV p s x=
    kappa p^2*sn p (omega p*x)^2-s*kappa p*omega p*cn p (omega p*x)*dn p (omega p*x):=by
  unfold fermionV radialVelocity accel sh ch kappa
  have H:=d0_sq p
  field_simp [(d0_pos p).ne']
  rw [H]
  ring

#print axioms dirac_square_plus
#print axioms dirac_square_minus
#print axioms fermionV_partner
#print axioms V_true_elliptic
end AdS5CFT4.Perturbative.GKP.Lame
