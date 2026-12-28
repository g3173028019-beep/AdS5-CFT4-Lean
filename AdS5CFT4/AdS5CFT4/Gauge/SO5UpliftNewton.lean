import AdS5CFT4.Gauge.SO5UpliftMetric
import AdS5CFT4.Gauge.SO6CriticalClassification
/-! Independent physical Einstein-Hilbert coefficient at the exact
nonround SO(5) background. In the ten-dimensional scalar curvature,
the external Ricci scalar has warp factor e^(−2A); the true coordinate
volume is e^(5A+B+4C) times the two unwarped chart measures. The
resulting Newton weight exactly equals the round S5 measure locally.
This tests the physical principal EH normalization with 3a⁶=1.
Warp derivative terms do not contribute to the external two-derivative
Ricci scalar when T is held constant. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open Real Set
def EHweight(a t:ℝ):ℝ:=exp (3*LA a t+LB a t+4*LC a t)
theorem exact_EH_weight {a t:ℝ}(ha:0<a)(hn:3*a^6=1)(ht:t∈Ioo 0 π):
    EHweight a t=sin t^4:=by
  have d:=sqrt_pos.2 (Delta_pos ha t)
  have D:sqrt (Delta a t)^2=Delta a t:=sq_sqrt (Delta_pos ha t).le
  apply (pow_left_inj₀ (by unfold EHweight;positivity) (by positivity) (by decide:2≠0)).mp
  have R:(EHweight a t)^2=(E (LA a t))^3*E (LB a t)*(E (LC a t))^4:=by
    unfold EHweight E;rw [←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add]
    congr 1 <;>norm_num <;>ring
  -- parentheses on the whole function value are required
  change (EHweight a t)^2=(sin t^4)^2
  rw [R,external_scale ha,radial_scale ha,sphere_scale ha ht]
  field_simp [ha.ne',d.ne']
  linear_combination -sin t^8*hn

def nonroundRadius(a:ℝ):ℝ:=sqrt (2/(3*a^2))
theorem radius_cube_ratio:
    nonroundRadius SO6.squashScale ^3=2*sqrt 2/3:=by
  let a:=SO6.squashScale
  have ha:0<a:=SO6.squashScale_pos
  have hn:3*a^6=1:=SO6.squashScale_norm
  have d:0<2/(3*a^2):=by positivity
  have J:nonroundRadius a ^2=2/(3*a^2):=sq_sqrt d.le
  apply (pow_left_inj₀ (by unfold nonroundRadius;positivity) (by positivity) (by decide:2≠0)).mp
  change ((nonroundRadius a)^3)^2=(2*sqrt 2/3)^2
  rw [show ((nonroundRadius a)^3)^2=((nonroundRadius a)^2)^3 by ring,J]
  simp only [div_pow,mul_pow,sq_sqrt (by norm_num:0≤(2:ℝ))]
  field_simp [ha.ne']
  nlinarith only [hn]
/-- The classical zero-mode EH anomaly readout a=c=πL³/(8G5)
therefore has the ratio 2√2/3 for the two exact classical extrema
at common flux and Newton constant; BF instability remains. -/
theorem classical_anomaly_ratio {G:ℝ}(hG:0<G):
    (π*nonroundRadius SO6.squashScale ^3/(8*G))/(π/(8*G))=2*sqrt 2/3:=by
  rw [radius_cube_ratio]
  field_simp [hG.ne',pi_pos.ne']
  <;>ring
#print axioms exact_EH_weight
#print axioms radius_cube_ratio
#print axioms classical_anomaly_ratio
end AdS5CFT4.Gauge.SO5Uplift
