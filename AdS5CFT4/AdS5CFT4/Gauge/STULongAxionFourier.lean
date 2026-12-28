import AdS5CFT4.Gauge.STULongAxionCurrentJet
/-! Genuine separated Fourier jets of the finite-k longitudinal
current. There is no diagonal probe approximation: the Einstein
metric perturbations h_tt,h_tz,h_zz and both scalar moduli occur
in the actual Maxwell/dual-axion equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set
open scoped Topology
def phase(s k:ℂ)(t l:ℝ):ℂ:=Complex.exp (s*(t:ℂ)+Complex.I*k*(l:ℂ))
def wave(s k:ℂ)(u:ℝ→ℂ)(t r l:ℝ):ℂ:=phase s k t l*u r
theorem time_jet(s k:ℂ)(u:ℝ→ℂ)(t r l:ℝ):
    HasDerivAt (fun t=>wave s k u t r l) (s*wave s k u t r l) t:=by
  unfold wave phase
  apply (((((hasDerivAt_id' t).ofReal_comp).const_mul s).add_const (Complex.I*k*(l:ℂ))).cexp.mul_const (u r)).congr_deriv
  norm_num <;>ring
theorem space_jet(s k:ℂ)(u:ℝ→ℂ)(t r l:ℝ):
    HasDerivAt (wave s k u t r) (Complex.I*k*wave s k u t r l) l:=by
  unfold wave phase
  apply (((((hasDerivAt_id' l).ofReal_comp).const_mul (Complex.I*k)).const_add (s*(t:ℂ))).cexp.mul_const (u r)).congr_deriv
  norm_num <;>ring
theorem radial_jet(s k:ℂ){u:ℝ→ℂ}{du:ℂ}{r:ℝ}(J:HasDerivAt u du r)(t l:ℝ):
    HasDerivAt (fun r=>wave s k u t r l) (phase s k t l*du) r:=J.const_mul _
theorem phase_nonzero(s k:ℂ)(t l:ℝ):phase s k t l≠0:=Complex.exp_ne_zero _
structure Profile where
  M : ℝ→Base
  B : ℝ→ℝ
  x : ℝ→ℝ
  q : ℝ
  ψ : ℝ→ℂ
  ψD : ℝ→ℂ
  tt : ℝ→ℂ
  tz : ℝ→ℂ
  zz : ℝ→ℂ
  db : ℝ→ℂ
  dx : ℝ→ℂ
  s : ℂ
  k : ℂ
def rhoY(P:Profile)(r:ℝ):ℝ:=(P.M r).ρ*Y (P.B r) (P.x r)
def dilution(P:Profile)(r:ℝ):ℂ:=(P.tt r+P.zz r)/2-4*P.db r+2*P.dx r
def timeCurrent(P:Profile)(r:ℝ):ℂ:=
  (rhoY P r:ℂ)*(-P.s*P.ψ r/(P.M r).A+P.q*P.tz r/((P.M r).A*(P.M r).C))
def spatialCurrent(P:Profile)(r:ℝ):ℂ:=
  (rhoY P r:ℂ)/((P.M r).C:ℂ)*(Complex.I*P.k*P.ψ r+(P.q:ℂ)*(dilution P r-P.zz r))
def radialCurrent(P:Profile)(r:ℝ):ℂ:=
  (rhoY P r:ℂ)*P.ψD r/((P.M r).D:ℂ)
def residual(P:Profile)(r:ℝ):ℂ:=
  deriv (radialCurrent P) r-(rhoY P r:ℂ)*
    (P.s^2/((P.M r).A:ℂ)+P.k^2/((P.M r).C:ℂ))*P.ψ r+
      (rhoY P r:ℂ)*(P.q:ℂ)*(P.s*P.tz r/(((P.M r).A:ℂ)*((P.M r).C:ℂ))+
        Complex.I*P.k/((P.M r).C:ℂ)*(dilution P r-P.zz r))
def divergence(P:Profile)(t r l:ℝ):ℂ:=
  deriv (fun t=>wave P.s P.k (timeCurrent P) t r l) t+
  deriv (fun r=>wave P.s P.k (radialCurrent P) t r l) r+
  deriv (wave P.s P.k (spatialCurrent P) t r) l
theorem actual_longitudinal_rows(P:Profile)(t r l:ℝ)(J:DifferentiableAt ℝ (radialCurrent P) r):
    divergence P t r l=phase P.s P.k t l*residual P r:=by
  unfold divergence
  rw [(time_jet _ _ _ _ _ _).deriv,(radial_jet _ _ J.hasDerivAt _ _).deriv,(space_jet _ _ _ _ _ _).deriv]
  unfold wave timeCurrent spatialCurrent residual
  linear_combination (phase P.s P.k t l*(rhoY P r:ℂ)/((P.M r).C:ℂ)*P.k^2*P.ψ r)*Complex.I_sq
theorem exact_mode_iff(P:Profile)(t r l:ℝ)(J:DifferentiableAt ℝ (radialCurrent P) r):
    divergence P t r l=0↔residual P r=0:=by
  rw [actual_longitudinal_rows P t r l J]
  exact mul_eq_zero_iff_left (phase_nonzero _ _ _ _)
#print axioms actual_longitudinal_rows
#print axioms exact_mode_iff
end AdS5CFT4.Gauge.STULongDual
