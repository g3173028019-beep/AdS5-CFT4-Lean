import AdS5CFT4.Moduli.D3EllipsoidTTIR
import AdS5CFT4.Moduli.D3EllipsoidPowerTail
/-! Actual conformal radial distance and inverse-square endpoint
of the tensor equation. For m zero axes the lapse behaves as
r^(1−m/2), derived from the confocal geometry. This tests whether
the conformal interval ends at finite distance, and the actual
scale-invariant coefficient where it does. No choice of boundary
self-adjoint extension or complete spectral theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Finset MeasureTheory Set
open scoped BigOperators Topology
def lapseZ (L:ℝ)(a:R6)(r:ℝ):ℝ:=L^2*r/(q a r*sqrt (q a r))
def lapseCoeff (L:ℝ)(a:R6)(r:ℝ):ℝ:=L^2/sqrt (q a r^3/r^mCount a)
def pIR (a:R6):ℝ:=1-(mCount a:ℝ)/2
def tailZ (L:ℝ)(a:R6)(r:ℝ):ℝ:=∫x in (0:ℝ)..r,lapseZ L a x
def lapseIR (L:ℝ)(a:R6):ℝ:=L^2/sqrt (IRcharge a)
theorem lapse_positive {L r:ℝ}(lp:0<L)(rp:0<r)(a:R6):0<lapseZ L a r:=by
  unfold lapseZ;positivity [q_pos a r]
theorem actual_lapse_metric {L r:ℝ}(lp:0<L)(rp:0<r)(a:R6):
    lapseZ L a r= -(confRate L a r)⁻¹:=by
  rw [actual_conformal_lapse lp rp a]
  unfold lapseZ
  field_simp [lp.ne',rp.ne',(q_pos a r).ne',(sqrt_pos.2 (q_pos a r)).ne'] <;>ring
theorem lapse_measurable (L:ℝ)(a:R6):Measurable (lapseZ L a):=by
  unfold lapseZ q axis
  fun_prop
theorem actual_lapse_power {L r:ℝ}{a:R6}(lp:0<L)(rp:0<r):
    lapseZ L a r=lapseCoeff L a r*r^pIR a:=by
  have qd:=q_pos a r
  have hq:sqrt (q a r^3)=q a r*sqrt (q a r):=by
    rw [show q a r^3=(q a r)^2*q a r by ring,sqrt_mul (sq_nonneg _),sqrt_sq qd.le]
  have hpow:sqrt (r^mCount a)=r^((mCount a:ℝ)/2):=by
    rw [sqrt_eq_rpow,←rpow_natCast,←rpow_mul rp.le]
    congr 1;ring
  have E:r^pIR a=r/r^((mCount a:ℝ)/2):=by
    unfold pIR
    rw [rpow_sub rp,rpow_one]
  unfold lapseZ lapseCoeff
  rw [sqrt_div (pow_nonneg qd.le 3),hq,hpow,E]
  field_simp [qd.ne',(sqrt_pos.2 qd).ne',(rpow_pos_of_pos rp _).ne'] <;>ring
theorem lapseCoeff_limit {L:ℝ}{a:R6}(an:∀i,0≤a i):
    Tendsto (lapseCoeff L a) (𝓝[>]0) (𝓝 (lapseIR L a)):=by
  unfold lapseCoeff lapseIR
  have d:=IRcharge_pos an
  have T:Tendsto (fun r=>sqrt (q a r^3/r^mCount a)) (𝓝[>]0) (𝓝 (sqrt (IRcharge a))) :=
    continuous_sqrt.continuousAt.tendsto.comp (q_scaled_limit an)
  exact tendsto_const_nhds.div T (sqrt_pos.2 d).ne'
theorem pIR_finite {a:R6}(h:mCount a≤3): -1<pIR a:=by
  unfold pIR;have e:(mCount a:ℝ)≤3:=by exact_mod_cast h
  linarith
theorem pIR_infinite {a:R6}(h:4≤mCount a):pIR a≤ -1:=by
  unfold pIR;have e:(4:ℝ)≤mCount a:=by exact_mod_cast h
  linarith
theorem actual_finite_conformal_endpoint {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(h:mCount a≤3):
    ∀ᶠ r in 𝓝[>] (0:ℝ),IntervalIntegrable (lapseZ L a) volume 0 r:=by
  have d:0<lapseIR L a:=div_pos (sq_pos_of_pos lp) (sqrt_pos.2 (IRcharge_pos an))
  have H:=weighted_power_bounds (pIR_finite h) (show lapseIR L a-1<lapseIR L a by linarith)
    (show lapseIR L a<lapseIR L a+1 by linarith) (by positivity)
    (lapse_measurable L a) (fun x xp=>(lapse_positive lp xp a).le)
    (fun x xp=>actual_lapse_power lp xp) (lapseCoeff_limit an)
  exact H.mono (fun r hr=>hr.1)
theorem actual_infinite_conformal_endpoint {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(h:4≤mCount a)
    {r:ℝ}(rp:0<r):
    ¬IntervalIntegrable (lapseZ L a) volume 0 r:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le rp.le]
  have d:0<lapseIR L a:=div_pos (sq_pos_of_pos lp) (sqrt_pos.2 (IRcharge_pos an))
  exact weighted_power_divergence (pIR_infinite h) d (fun x xp=>actual_lapse_power lp xp)
    (lapseCoeff_limit an) rp
theorem actual_tail_scale {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(h:mCount a≤3):
    Tendsto (fun r=>tailZ L a r/r^(pIR a+1)) (𝓝[>]0) (𝓝 (lapseIR L a/(pIR a+1))):=
  weighted_power_tail_limit (pIR_finite h) (div_pos (sq_pos_of_pos lp) (sqrt_pos.2 (IRcharge_pos an)))
    (lapse_measurable L a) (fun x xp=>(lapse_positive lp xp a).le)
    (fun x xp=>actual_lapse_power lp xp) (lapseCoeff_limit an)
def inverseSquareCoeff (a:R6):ℝ:=(mCount a:ℝ)*(3*(mCount a:ℝ)-8)/(16*(pIR a+1)^2)
theorem exact_IR_inverse_square {L:ℝ}{a:R6}(lp:0<L)(an:∀i,0≤a i)(h:mCount a≤3):
    Tendsto (fun r=>tailZ L a r^2*potentialTT L a r) (𝓝[>]0) (𝓝 (inverseSquareCoeff a)):=by
  have d:=IRcharge_pos an
  have pp:0<pIR a+1:=by have j:=pIR_finite h;linarith
  have H:=((actual_tail_scale lp an h).pow 2).mul (exact_IR_scaled lp an)
  have E:(lapseIR L a/(pIR a+1))^2*IRcoeff L a=inverseSquareCoeff a:=by
    unfold lapseIR IRcoeff inverseSquareCoeff
    rw [div_pow,div_pow,sq_sqrt d.le]
    field_simp [lp.ne',d.ne',pp.ne'] <;>ring
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r rp
  have positive:0<r:=rp
  have e:(r^(pIR a+1))^2=r^4/r^mCount a:=by
    rw [←rpow_natCast (r^(pIR a+1)) 2,←rpow_mul positive.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (pIR a+1)*(2:ℝ)=4-(mCount a:ℝ) by unfold pIR;ring,
      rpow_sub positive,show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,rpow_natCast,rpow_natCast]
  simp only [div_pow,e]
  field_simp [pow_ne_zero 4 positive.ne',pow_ne_zero (mCount a) positive.ne']<;>ring
theorem three_active_inverse_square {a:R6}(h:mCount a=3):inverseSquareCoeff a=3/4:=by unfold inverseSquareCoeff pIR;rw [h];norm_num
theorem four_active_inverse_square {a:R6}(h:mCount a=2):inverseSquareCoeff a= -1/4:=by unfold inverseSquareCoeff pIR;rw [h];norm_num
theorem five_active_inverse_square {a:R6}(h:mCount a=1):inverseSquareCoeff a= -5/36:=by unfold inverseSquareCoeff pIR;rw [h];norm_num
#print axioms actual_finite_conformal_endpoint
#print axioms actual_infinite_conformal_endpoint
#print axioms exact_IR_inverse_square
#print axioms four_active_inverse_square
end AdS5CFT4.Moduli.Ellipsoid
