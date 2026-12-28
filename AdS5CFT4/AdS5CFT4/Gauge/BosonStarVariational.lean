import AdS5CFT4.Gauge.BosonStarMatter
/-! Radial rotating axion-dilaton Euler–Lagrange from the original canonical
disk sigma model and the actual metric volume e^(−d)r³. A single oscillatory
phase and purely radial amplitude is an invariant classical stress ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.BosonStar
open Real

def K1(ρ:ℝ):ℝ:=ρ/(1-ρ^2/4)^3
theorem K_jet {ρ:ℝ}(h:ρ^2<4):HasDerivAt K (K1 ρ) ρ:=by
  have D:1-ρ^2/4≠0:=by linarith
  have B:=(((hasDerivAt_id' ρ).pow 2).div_const 4).const_sub 1
  convert (hasDerivAt_const ρ (1:ℝ)).div (B.pow 2) (pow_ne_zero _ D) using 1
  · rfl
  · unfold K1;simp only [Pi.pow_apply];field_simp [D] <;>ring

def density(F d r ω ρ p:ℝ):ℝ:= -r^3*exp (-d)/2*K ρ*(F*p^2-exp (2*d)*ω^2*ρ^2/F)

theorem radial_kinetic_variation(F d r ω ρ p:ℝ):
    HasDerivAt (density F d r ω ρ) (-r^3*exp (-d)*K ρ*F*p) p:=by
  have H:=(((hasDerivAt_id' p).pow 2).const_mul F).sub_const (exp (2*d)*ω^2*ρ^2/F)
  convert H.const_mul (-r^3*exp (-d)/2*K ρ) using 1
  · rfl
  · ring

theorem radial_amplitude_variation(F d r ω p:ℝ){ρ:ℝ}(h:ρ^2<4):
    HasDerivAt (fun ρ=>density F d r ω ρ p)
      (-r^3*exp (-d)/2*K1 ρ*(F*p^2-exp (2*d)*ω^2*ρ^2/F)+
        r^3*exp d*ω^2/F*K ρ*ρ) ρ:=by
  have T:=((((hasDerivAt_id' ρ).pow 2).const_mul (exp (2*d)*ω^2)).div_const F).const_sub (F*p^2)
  convert ((K_jet h).mul T).const_mul (-r^3*exp (-d)/2) using 1
  · funext x;simp [density];ring
  · have e:exp (-d)*exp (2*d)=exp d:=by rw [←exp_add];congr 1;ring
    simp only [Pi.pow_apply]
    linear_combination -r^3*(ω^2/F)*K ρ*ρ*e

/-- The original Euler equation in ordinary radial derivatives, using
the true variational momentum of the amplitude. -/
def radialWave(F d ρ p:ℝ→ℝ)(ω r:ℝ):ℝ:=
    deriv (fun s=>s^3*exp (-d s)*K (ρ s)*F s*p s) r+
    r^3*exp (d r)*ω^2/F r*K (ρ r)*ρ r-
    r^3*exp (-d r)/2*K1 (ρ r)*(F r*(p r)^2-exp (2*d r)*ω^2*(ρ r)^2/F r)

theorem actual_radial_euler(F d ρ p:ℝ→ℝ)(ω r:ℝ)(h:(ρ r)^2<4):
    deriv (fun a=>density (F r) (d r) r ω a (p r)) (ρ r)-
      deriv (fun s=>deriv (density (F s) (d s) s ω (ρ s)) (p s)) r=
      radialWave F d ρ p ω r:=by
  simp_rw [(radial_kinetic_variation _ _ _ _ _ _).deriv]
  rw [(radial_amplitude_variation _ _ _ _ _ h).deriv]
  have E:(fun s=> -s^3*exp (-d s)*K (ρ s)*F s*p s)=
     (fun s=> -(s^3*exp (-d s)*K (ρ s)*F s*p s)):=by funext s;ring
  rw [E,deriv.fun_neg]
  unfold radialWave
  ring
#print axioms K_jet
#print axioms actual_radial_euler
end AdS5CFT4.Gauge.BosonStar
