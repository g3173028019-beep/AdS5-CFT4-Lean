import AdS5CFT4.Localization.CaloronReducedCurvature
/-! Actual four-dimensional compact period, angular measure,
and radial integral for the already proved reduced PS profile.
The inherited endpoint is the existing theorem
Moduli.SU2Monopole.measured_total_radial_energy: ∫ r²ρ = v.
It is an explicit premise here rather than restoring that source's
long unrelated DBI/transverse import closure. Our literal psK,
psH, psDensity coincide definitionally with that radial expression
up to the named namespace. This does not supply the missing
Cartesian reduction or whole multi-constituent caloron solution. -/
noncomputable section
open Real Finset Set MeasureTheory
open scoped Interval
namespace AdS5CFT4.Localization.Caloron

def volumeJac(r θ:ℝ):ℝ:=r^2*sin θ
def radialMeasure(f:ℝ→ℝ):ℝ:=
  ∫r in Ioi (0:ℝ),∫φ in (0:ℝ)..2*π,∫θ in (0:ℝ)..π,volumeJac r θ*f r

theorem angular_period(f:ℝ→ℝ)(r:ℝ):
    (∫φ in (0:ℝ)..2*π,∫θ in (0:ℝ)..π,volumeJac r θ*f r)=4*π*r^2*f r:=by
  have E:(fun θ:ℝ=>volumeJac r θ*f r)=(fun θ=> (r^2*f r)*sin θ):=by
    ext θ;unfold volumeJac;ring
  simp_rw [E,intervalIntegral.integral_const_mul,integral_sin]
  norm_num [cos_pi,cos_zero]
  ring

theorem actual_radial_measure(f:ℝ→ℝ):
    radialMeasure f=4*π*(∫r in Ioi (0:ℝ),r^2*f r):=by
  unfold radialMeasure
  simp_rw [angular_period, mul_assoc,integral_const_mul]

def periodAction(v g L:ℝ):ℝ:=
  ∫t in (0:ℝ)..L,∫r in Ioi (0:ℝ),∫φ in (0:ℝ)..2*π,∫θ in (0:ℝ)..π,
    volumeJac r θ*actionDensity g (psField v r (radialDirection θ φ)) (psField v r (radialDirection θ φ))
def periodCharge(v L:ℝ):ℝ:=
  ∫t in (0:ℝ)..L,∫r in Ioi (0:ℝ),∫φ in (0:ℝ)..2*π,∫θ in (0:ℝ)..π,
    volumeJac r θ*pontryaginDensity (psField v r (radialDirection θ φ)) (psField v r (radialDirection θ φ))

theorem actual_period_action(v g L:ℝ)(H:(∫r in Ioi (0:ℝ),r^2*psDensity v r)=v):
    periodAction v g L=L*(4*π*v/g):=by
  unfold periodAction
  simp_rw [(actual_ps_densities v _ g _ _).1]
  change (∫t in (0:ℝ)..L,radialMeasure (fun r=>psDensity v r/g))=_
  rw [actual_radial_measure]
  have E:(fun r:ℝ=>r^2*(psDensity v r/g))=(fun r=> (r^2*psDensity v r)/g):=by ext r;ring
  simp_rw [E,integral_div,H,intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring
  simp

theorem actual_period_charge(v L:ℝ)(H:(∫r in Ioi (0:ℝ),r^2*psDensity v r)=v):
    periodCharge v L=L*v/(2*π):=by
  unfold periodCharge
  simp_rw [(actual_ps_densities v _ 1 _ _).2]
  change (∫t in (0:ℝ)..L,radialMeasure (fun r=>psDensity v r/(8*π^2)))=_
  rw [actual_radial_measure]
  have E:(fun r:ℝ=>r^2*(psDensity v r/(8*π^2)))=(fun r=> (r^2*psDensity v r)/(8*π^2)):=by ext r;ring
  simp_rw [E,integral_div,H,intervalIntegral.integral_const]
  simp [smul_eq_mul]
  field_simp [pi_ne_zero]
  <;>ring

variable {n:ℕ}
def higgsGap(L:ℝ)(μ:colors n→ℝ)(i:colors n):ℝ:=2*π/L*gap μ i
def constituentAction(L g:ℝ)(μ:colors n→ℝ)(i:colors n):ℝ:=periodAction (higgsGap L μ i) g L
def constituentCharge(L:ℝ)(μ:colors n→ℝ)(i:colors n):ℝ:=periodCharge (higgsGap L μ i) L

theorem constituent_bridge{L:ℝ}(H:L≠0)(g:ℝ)(μ:colors n→ℝ)(i:colors n)
    (R:(∫r in Ioi (0:ℝ),r^2*psDensity (higgsGap L μ i) r)=higgsGap L μ i):
    constituentAction L g μ i=8*π^2/g*gap μ i ∧
    constituentCharge L μ i=gap μ i:=by
  rw [constituentAction,constituentCharge,actual_period_action _ _ _ R,actual_period_charge _ _ R]
  unfold higgsGap
  constructor
  · field_simp [H] <;>ring
  · field_simp [H,pi_ne_zero] <;>ring

theorem total_constituent_bridge{L:ℝ}(H:L≠0)(g:ℝ)(μ:colors n→ℝ)
    (R:∀i:colors n,(∫r in Ioi (0:ℝ),r^2*psDensity (higgsGap L μ i) r)=higgsGap L μ i):
    (∑i:colors n,constituentAction L g μ i)=8*π^2/g ∧
    (∑i:colors n,constituentCharge L μ i)=1:=by
  simp_rw [(constituent_bridge H g μ _ (R _)).1,(constituent_bridge H g μ _ (R _)).2]
  rw [←mul_sum,gap_sum,mul_one]
  simp
theorem uniform_bridge{L:ℝ}(H:L≠0)(g:ℝ)(n:ℕ)(i:colors n)
    (R:(∫r in Ioi (0:ℝ),r^2*psDensity (higgsGap L (uniform n) i) r)=higgsGap L (uniform n) i):
    constituentAction L g (uniform n) i=8*π^2/g/((n:ℝ)+1) ∧
    constituentCharge L (uniform n) i=1/((n:ℝ)+1):=by
  rw [(constituent_bridge H g _ _ R).1,(constituent_bridge H g _ _ R).2,uniform_gap]
  constructor <;>ring

#print axioms actual_period_action
#print axioms actual_period_charge
#print axioms constituent_bridge
#print axioms total_constituent_bridge
end AdS5CFT4.Localization.Caloron
