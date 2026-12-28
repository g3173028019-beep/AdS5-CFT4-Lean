import AdS5CFT4.Gauge.STUCriticalZeroMode
/-! Genuine normalizable metric perturbation completing the
one-charge static gauge mode. Its derivative is the continuation of
the nonzero-frequency Einstein constraint. The full static Maxwell
momentum is constant and produces the separate coherent Drude weight,
not the regular incoherent conductivity. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter AdS5CFT4.Moduli.STU
open scoped Topology
def zeroMetric(q M r:ℝ):ℝ:=sqrt (M*q)/(2*r^2*(r^2+q))
theorem actual_background_charge {q M r:ℝ}(qp:0≤q)(mp:0<M)(rp:0<r):
    fluxD (Z q r) (cRad q r) (X q r) (E q M r)=2*sqrt (M*q)∧
    Z q r*E q M r/X q r=2*sqrt (M*q)/((r^2+q)*r^3):=by
  have Q:=qSingle_nonneg qp
  let Y:=rootP (qSingle q) r
  have yp:0<Y:=AdS5CFT4.Moduli.STU.root_pos _ _
  have Bp:0<r^2+q:=by positivity
  have T:Y^6=(r^2+q)*r^4:=by rw [root_six rp Q];unfold P B qSingle;norm_num <;>ring
  have Z0:Z q r=(r^2+q)^2/Y^4:=by
    unfold Z
    rw [STUDC.gaugeWeight_value rp Q]
    rfl
  have SX:sqrt (X q r)=Y:=by unfold X xEF;norm_num;exact sqrt_sq yp.le
  have C0:cRad q r=r/Y:=rfl
  have X0:X q r=Y^2:=by unfold X xEF;norm_num;rfl
  have E0:E q M r=2*r*sqrt (M*q)/(r^2+q)^2:=by
    unfold E ED w B qSingle;norm_num;ring
  unfold fluxD
  rw [Z0,SX,C0,X0,E0]
  constructor
  · field_simp [yp.ne',rp.ne',Bp.ne']
  · calc
      _=2*r*sqrt (M*q)/Y^6:=by field_simp [yp.ne',Bp.ne'] <;>ring
      _=_:=by rw [T];field_simp [rp.ne',Bp.ne'] <;>ring
theorem actual_zero_metric_jet {q M r:ℝ}(qp:0≤q)(mp:0<M)(rp:0<r):
    HasDerivAt (zeroMetric q M) (-(Z q r*E q M r/X q r)*zeroGauge q r) r:=by
  rw [(actual_background_charge qp mp rp).2]
  unfold zeroMetric zeroGauge
  have A:HasDerivAt (fun s:ℝ=>2*s^2*(s^2+q))
      (4*r*(r^2+q)+2*r^2*(2*r)) r:=by
    convert (((hasDerivAt_pow 2 r).const_mul 2).fun_mul ((hasDerivAt_pow 2 r).add_const q)) using 1
    norm_num <;>first | left;ring | ring
  apply ((hasDerivAt_const r (sqrt (M*q))).div A (by positivity)).congr_deriv
  field_simp [rp.ne',show r^2+q≠0 by positivity]
  <;>ring
theorem actual_uv_metric(q M:ℝ):Tendsto (zeroMetric q M) atTop (𝓝 0):=by
  have A:Tendsto (fun r:ℝ=>r^2) atTop atTop:=tendsto_pow_atTop (by decide)
  have B:Tendsto (fun r:ℝ=>r^2+q) atTop atTop:=A.atTop_add tendsto_const_nhds
  have Q: Tendsto (fun r:ℝ=>2*r^2*(r^2+q)) atTop atTop:=
    (Tendsto.const_mul_atTop (by norm_num:0<(2:ℝ)) A).atTop_mul_atTop₀ B
  exact tendsto_const_nhds.div_atTop Q
theorem actual_full_static_current {q M r:ℝ}(qp:0≤q)(mp:0<M)(rp:0<r):
    kinetic q M r*deriv (zeroGauge q) r+
      fluxD (Z q r) (cRad q r) (X q r) (E q M r)*zeroMetric q M r=q:=by
  rw [(actual_regular_zero_eq qp mp rp).1,(actual_background_charge qp mp rp).1]
  unfold zeroFlux zeroMetric
  field_simp [rp.ne',show r^2+q≠0 by positivity]
  rw [show sqrt (q*M)^2=q*M from sq_sqrt (mul_nonneg qp mp.le)]
  ring
theorem independent_Drude_weight {G h x:ℝ}(gp:0<G)(hp:0<h)(xp:0<x):
    h^2*x^2/(16*π*G)=(rho G h x)^2/(4*energy G h x/3):=by
  unfold rho energy
  field_simp [gp.ne',hp.ne',pi_ne_zero,show 1+x^2≠0 by positivity]
  rw [show root x^2=1+x^2 from sq_sqrt (by positivity)]
  <;>ring
#print axioms actual_zero_metric_jet
#print axioms actual_full_static_current
#print axioms independent_Drude_weight
end AdS5CFT4.Gauge.STUCritical
