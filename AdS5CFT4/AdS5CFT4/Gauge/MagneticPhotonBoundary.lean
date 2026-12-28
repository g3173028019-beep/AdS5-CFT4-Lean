import AdS5CFT4.Gauge.MagneticPhotonEquation
/-! Actual four-dimensional transverse photon with finite k.
Source coupling +A·J and Lorentz signature (−,+,+,+).
For A_y=e^(st+ikz) a the original ∂_μ F^{μy} equals
−(s²+k²)A_y. The magnetic diffusion condition is thus
(l²+p)A0+ε Z_ren=0 with physical ε=e_b² L/g5². -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticPhoton
open Complex

def wave(s k a:ℂ)(t z:ℝ):ℂ:=Complex.exp (s*(t:ℂ)+I*k*(z:ℂ))*a
def raisedE(s k a:ℂ)(t z:ℝ):ℂ:= -(deriv (fun u=>wave s k a u z) t)
def raisedB(s k a:ℂ)(t z:ℝ):ℂ:=deriv (fun u=>wave s k a t u) z
def boundaryDiv(s k a:ℂ)(t z:ℝ):ℂ:=
  deriv (fun u=>raisedE s k a u z) t+deriv (fun u=>raisedB s k a t u) z

theorem wave_time(s k a:ℂ)(t z:ℝ):HasDerivAt (fun u=>wave s k a u z) (s*wave s k a t z) t:=by
  unfold wave
  have D:=((((hasDerivAt_id' t).ofReal_comp.const_mul s).add_const (I*k*(z:ℂ))).cexp).mul_const a
  apply D.congr_deriv
  push_cast;ring

theorem wave_space(s k a:ℂ)(t z:ℝ):HasDerivAt (fun u=>wave s k a t u) (I*k*wave s k a t z) z:=by
  unfold wave
  have D:=((((hasDerivAt_id' z).ofReal_comp.const_mul (I*k)).const_add (s*(t:ℂ))).cexp).mul_const a
  apply D.congr_deriv
  push_cast;ring

theorem actual_boundary_div(s k a:ℂ)(t z:ℝ):
    boundaryDiv s k a t z = -(s^2+k^2)*wave s k a t z:=by
  unfold boundaryDiv raisedE raisedB
  simp_rw [(wave_time s k a _ _).deriv,(wave_space s k a _ _).deriv]
  have D:HasDerivAt (fun u=> -(s*wave s k a u z)) (-(s*(s*wave s k a t z))) t:=
    ((wave_time s k a t z).const_mul s).neg
  rw [D.deriv]
  have J:=((wave_space s k a t z).const_mul (I*k)).deriv
  rw [J]
  ring_nf
  simp [Complex.I_sq] <;>ring

theorem actual_mixed_condition {L H g2 eb2:ℝ}(lp:0<L)(Hp:0<H)(gp:0<g2)
    (l k A0 Z:ℂ):
    let s:=l*(H:ℂ)/(L:ℂ)^2
    let q:=k*(H:ℂ)/(L:ℂ)^2;
    -(s^2+q^2)*A0+(eb2:ℂ)*(-((H^2/(L^3*g2):ℝ):ℂ)*Z)=0 ↔
      (l^2+k^2)*A0+((eb2*L/g2:ℝ):ℂ)*Z=0:=by
  intro s q
  have E:-(s^2+q^2)*A0+(eb2:ℂ)*(-((H^2/(L^3*g2):ℝ):ℂ)*Z)=
      -((H^2/L^4:ℝ):ℂ)*((l^2+k^2)*A0+((eb2*L/g2:ℝ):ℂ)*Z):=by
    dsimp only [s,q]
    push_cast
    field_simp [ofReal_ne_zero.mpr lp.ne',ofReal_ne_zero.mpr gp.ne'] <;>ring
  rw [E,mul_eq_zero]
  simp [Hp.ne',lp.ne']

#print axioms actual_boundary_div
#print axioms actual_mixed_condition
end AdS5CFT4.Gauge.MagneticPhoton
