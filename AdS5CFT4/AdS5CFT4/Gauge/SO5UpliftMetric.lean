import AdS5CFT4.Gauge.SO5UpliftProfile
/-! Exact exponents of the original warped metric and Freund–Rubin
amplitude. In the conventions with internal magnetic orientation
positive the external orthonormal component is −q; reversing the
orientation of the external volume changes this sign but not stress.
No round internal Ricci is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open Real Set
theorem external_scale {a:ℝ}(ha:0<a)(t:ℝ):
    E (LA a t)=sqrt (Delta a t):=by
  unfold E LA
  rw [show 2*(log (Delta a t)/4)=log (Delta a t)/2 by ring,
    ←log_sqrt (Delta_pos ha t).le,exp_log (sqrt_pos.2 (Delta_pos ha t))]
theorem radial_scale {a:ℝ}(ha:0<a)(t:ℝ):
    E (LB a t)=sqrt (Delta a t)/(3*a^2):=by
  unfold E LB
  rw [show 2*(LA a t-log a-log 3/2)=2*LA a t-2*log a-log 3 by ring,
    exp_sub,exp_sub,show exp (2*log a)=(exp (log a))^2 by rw [←exp_nat_mul];norm_num,exp_log ha,exp_log (by norm_num:0<(3:ℝ))]
  change E (LA a t)/a^2/3=_
  rw [external_scale ha]
  ring
theorem sphere_scale {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π):
    E (LC a t)=sin t^2/(a*sqrt (Delta a t)):=by
  unfold E LC
  rw [show 2*(log (sin t)-log a/2-LA a t)=2*log (sin t)-log a-2*LA a t by ring,
    exp_sub,exp_sub,show exp (2*log (sin t))=(exp (log (sin t)))^2 by rw [←exp_nat_mul];norm_num,exp_log (sine_pos ht),exp_log ha]
  change sin t^2/a/E (LA a t)=_
  rw [external_scale ha]
  ring

def fluxPotential(a t:ℝ):ℝ:=
  2*(a^2*sin t^2+9*a^2*cos t^2)-8*a*Delta a t
theorem actual_flux_potential(a t:ℝ):fluxPotential a t= -6*a^2:=by
  unfold fluxPotential Delta
  linear_combination (2*a^2)*(sin_sq_add_cos_sq t)
def potential(a:ℝ):ℝ:=(2*(14*a^2)-(8*a)^2)/2
theorem actual_5d_potential(a:ℝ):potential a= -18*a^2:=by unfold potential;ring
/-- At original 5d critical point the Einstein Ricci coefficient is V/3.
The normalized AdS reference block thus has sectional curvature K=−3a²/2. -/
theorem base_curvature(a:ℝ):4*(-3*a^2/2)=potential a/3:=by rw [actual_5d_potential];ring
def fluxAmp(a t:ℝ):ℝ:=6*a^2/exp (5*LA a t)
theorem electric_coefficient {a:ℝ}(ha:0<a)(t:ℝ):
    fluxAmp a t*exp (5*LA a t)= -fluxPotential a t:=by
  rw [actual_flux_potential];unfold fluxAmp;field_simp [(exp_pos _).ne']
  <;>ring
theorem stress_scaled {a:ℝ}(ha:0<a)(t:ℝ):
    sqrt (Delta a t)*(fluxAmp a t)^2/4=9*a^4/(Delta a t)^2:=by
  have e:exp (4*LA a t)=Delta a t:=by
    unfold LA; rw [show 4*(log (Delta a t)/4)=log (Delta a t) by ring,exp_log (Delta_pos ha t)]
  have h:exp (5*LA a t)^2=E (LA a t)*(Delta a t)^2:=by
    rw [←exp_nat_mul,←e]
    unfold E
    rw [←exp_nat_mul,←exp_add]
    congr 1 <;> norm_num <;> ring
  unfold fluxAmp
  rw [div_pow,h,external_scale ha]
  have d:=Delta_pos ha t
  field_simp [(sqrt_pos.2 d).ne',d.ne']
  <;>ring
#print axioms external_scale
#print axioms radial_scale
#print axioms sphere_scale
#print axioms actual_flux_potential
#print axioms stress_scaled
end AdS5CFT4.Gauge.SO5Uplift
