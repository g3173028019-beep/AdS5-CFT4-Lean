import AdS5CFT4.Moduli.D3VolumeWarpPotential
/-! Actual cubic interaction in the fixed-five-form-flux 5d
breathing truncation. Canonical field φ=√(80/3) U. The third
ordinary derivative comes from the original independently
reduced exponential potential, not a chosen polynomial coupling.
The selected second-order scalar perturbation is on fixed
global AdS5, and does not assert the complete nonlinear dynamics. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalBreathing
open Real
open AdS5CFT4.Moduli.VolumeWarp

def a:ℝ:= -40/(3*canonicalScale)
def b:ℝ:= -16/(3*canonicalScale)
def Vd(L:ℝ)(n:ℕ)(φ:ℝ):ℝ:=
  8/L^2*a^n*exp (a*φ)-20/L^2*b^n*exp (b*φ)

theorem actual_V(L φ:ℝ):phiPotential L φ=Vd L 0 φ:=by
  unfold phiPotential Vd a b
  rw [potential_formula]
  have ea:-40*(φ/canonicalScale)/3=(-40/(3*canonicalScale))*φ:=by ring
  have eb:-16*(φ/canonicalScale)/3=(-16/(3*canonicalScale))*φ:=by ring
  rw [ea,eb]
  simp

theorem Vd_jet(L φ:ℝ)(n:ℕ):HasDerivAt (Vd L n) (Vd L (n+1) φ) φ:=by
  unfold Vd
  apply (((((hasDerivAt_id' φ).const_mul a).exp).const_mul (8/L^2*a^n)).sub
    ((((hasDerivAt_id' φ).const_mul b).exp).const_mul (20/L^2*b^n))).congr_deriv
  rw [pow_succ,pow_succ]
  simp only [mul_one]
  ring

theorem first_jet(L φ:ℝ):HasDerivAt (phiPotential L) (Vd L 1 φ) φ:=by
  rw [show phiPotential L=Vd L 0 from funext (actual_V L)]
  exact Vd_jet L φ 0

theorem actual_third(L:ℝ):HasDerivAt (deriv (deriv (phiPotential L))) (Vd L 3 0) 0:=by
  rw [show deriv (phiPotential L)=Vd L 1 from funext (fun t=>(first_jet L t).deriv),
    show deriv (Vd L 1)=Vd L 2 from funext (fun t=>(Vd_jet L t 1).deriv)]
  exact Vd_jet L 0 2

theorem cubic_coefficient {L:ℝ}(hl:0<L):
    Vd L 3 0= -1792/(3*canonicalScale*L^2) :=by
  have cs:=canonicalScale_pos
  have c2:=canonicalScale_sq
  unfold Vd a b
  simp only [mul_zero,exp_zero,mul_one]
  field_simp [hl.ne',cs.ne']
  nlinarith [c2]

theorem potential_cubic_nonzero {L:ℝ}(hl:0<L):
    HasDerivAt (deriv (deriv (phiPotential L))) (-1792/(3*canonicalScale*L^2)) 0 ∧
    -1792/(3*canonicalScale*L^2)≠0:=by
  constructor
  · rw [←cubic_coefficient hl];exact actual_third L
  · exact div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num) canonicalScale_pos.ne') (pow_ne_zero _ hl.ne'))

#print axioms first_jet
#print axioms actual_third
#print axioms potential_cubic_nonzero
end AdS5CFT4.Gauge.GlobalBreathing
