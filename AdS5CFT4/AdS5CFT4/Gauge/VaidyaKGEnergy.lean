import AdS5CFT4.Gauge.VaidyaKGEquation
/-! Actual null-slice canonical energy and radial energy current
from the original real scalar quadrature action. Explicit time
dependence of the Vaidya lapse prevents conservation: on shell
∂v E + ∂r F = -m′(v) r (Φ_r)²/(2 L⁵). This is a local geometric
energy identity, not a claim of conserved boundary energy in the
quench, and positivity is restricted to the exterior and M²≥0. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Real Set Filter
open scoped Topology
open AdS5CFT4.Gauge.Vaidya (f fr fv f_r f_v)
def energy (L m r k M2 p b:ℝ):ℝ:=weight L r/2*(f L m r*b^2+massTerm L r k M2*p^2)
def energyFlux (L m r a b:ℝ):ℝ:=momentumR L m r a b*a
theorem original_canonical_energy (L m r k M2 p a b:ℝ):
    momentumV L r b*a-action L m r k M2 p a b=energy L m r k M2 p b:=by
  unfold momentumV action energy
  ring
def energyVD (L m mD r k M2 p a b c:ℝ):ℝ:=
  weight L r/2*(fv L mD r*b^2+2*f L m r*b*c+2*massTerm L r k M2*p*a)
def fluxRD (L m r a b c d:ℝ):ℝ:=
  -weightD L r*(a+f L m r*b)*a-
    weight L r*(c+fr L m r*b+f L m r*d)*a-
    weight L r*(a+f L m r*b)*c
theorem actual_energy_jet {L k M2 r v md a c:ℝ}{m φ b:ℝ→ℝ}(lp:0<L)(rp:0<r)
    (M:HasDerivAt m md v)(P:HasDerivAt φ a v)(B:HasDerivAt b c v):
    HasDerivAt (fun t=>energy L (m t) r k M2 (φ t) (b t))
      (energyVD L (m v) md r k M2 (φ v) a (b v) c) v:=by
  unfold energy energyVD
  have A:=(f_v M lp rp).fun_mul (B.pow 2)
  have C:=(P.pow 2).const_mul (massTerm L r k M2)
  apply ((A.fun_add C).const_mul (weight L r/2)).congr_deriv
  simp only [Pi.pow_apply]
  ring
theorem actual_flux_jet {L m r c d:ℝ}{a b:ℝ→ℝ}(rp:0<r)
    (A:HasDerivAt a c r)(B:HasDerivAt b d r):
    HasDerivAt (fun u=>energyFlux L m u (a u) (b u)) (fluxRD L m r (a r) (b r) c d) r:=by
  unfold energyFlux fluxRD
  apply ((currentR_jet rp A B).fun_mul A).congr_deriv
  unfold momentumR
  ring
theorem energy_divergence (L m md r k M2 p a b c d:ℝ):
    energyVD L m md r k M2 p a b c+fluxRD L m r a b c d=
      -a*waveRow L m r k M2 p a b c d+weight L r/2*fv L md r*b^2:=by
  unfold energyVD fluxRD waveRow spatialRow
  ring
theorem actual_energy_balance {L k M2 v r md c d:ℝ}(lp:0<L)(rp:0<r)
    (m:ℝ→ℝ)(φ a b:ℝ→ℝ→ℝ)
    (M:HasDerivAt m md v)(P:HasDerivAt (fun t=>φ t r) (a v r) v)
    (B:HasDerivAt (fun t=>b t r) c v)(A:HasDerivAt (a v) c r)(D:HasDerivAt (b v) d r)
    (E:rawEL L k M2 m φ a b v r=0):
    deriv (fun t=>energy L (m t) r k M2 (φ t r) (b t r)) v+
      deriv (fun u=>energyFlux L (m v) u (a v u) (b v u)) r=
        -md*r/(2*L^5)*(b v r)^2:=by
  rw [(actual_energy_jet lp rp M P B).deriv,(actual_flux_jet rp A D).deriv,energy_divergence L (m v) md r k M2]
  rw [(physical_wave rp m φ a b B A D).mp E]
  unfold weight fv
  field_simp [lp.ne',rp.ne'] <;>ring
theorem physical_energy_nonneg {L m r k M2 p b:ℝ}(lp:0<L)(rp:0<r)
    (F:0≤f L m r)(M:0≤M2):0≤energy L m r k M2 p b:=by
  unfold energy weight massTerm
  positivity
theorem exact_energy_jump {L mP mM r k M2 p b:ℝ}(lp:0<L)(rp:0<r):
    energy L mP r k M2 p b-energy L mM r k M2 p b=
      -(mP-mM)*r/(2*L^5)*b^2:=by
  unfold energy weight f
  field_simp [lp.ne',rp.ne'] <;>ring
theorem positive_shell_energy_loss {L mP mM r k M2 p b:ℝ}(lp:0<L)(rp:0<r)(h:mM≤mP):
    energy L mP r k M2 p b≤energy L mM r k M2 p b:=by
  apply sub_nonpos.mp
  rw [exact_energy_jump lp rp]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr h)) rp.le) (by positivity)) (sq_nonneg _)
#print axioms actual_energy_balance
#print axioms exact_energy_jump
#print axioms positive_shell_energy_loss
end AdS5CFT4.Gauge.VaidyaKG
