import AdS5CFT4.Gauge.STUCriticalThermo
import AdS5CFT4.Gauge.STUCriticalVectorRows
/-! The regular static limit of the genuinely coupled one-charge
vector (after the nonzero-frequency Einstein constraint). Its
gauge field is not constant; the actual horizon amplitude produces
the incoherent conductivity suppression. Work with original STU
r coordinate and canonical 5d field, L=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter AdS5CFT4.Moduli.STU AdS5CFT4.Gauge
open scoped Topology
def qSingle(q:ℝ):Charge:=![q,0,0]
def X(q r:ℝ):ℝ:=xEF (qSingle q) 1 r
def cRad(q r:ℝ):ℝ:=cEF (qSingle q) r
def F(q M r:ℝ):ℝ:=fEF (qSingle q) M 1 r
def Z(q r:ℝ):ℝ:=STUDC.gaugeWeight (qSingle q) r 0
def E(q M r:ℝ):ℝ:=ED (qSingle q) M 1 r 0
def kinetic(q M r:ℝ):ℝ:=fluxH (Z q r) (X q r)*F q M r/cRad q r
def effectiveMass(q M r:ℝ):ℝ:=fluxD (Z q r) (cRad q r) (X q r) (E q M r)*Z q r*E q M r/X q r
def zeroGauge(q r:ℝ):ℝ:=1-q/(2*(r^2+q))
def zeroFlux(q M r:ℝ):ℝ:=q*(1-M/((r^2+q)*r^2))
theorem qSingle_nonneg {q:ℝ}(qp:0≤q)(i:Fin 3):0≤qSingle q i:=by fin_cases i <;>simp [qSingle,qp]
theorem physical_vector_coefficients {q M r:ℝ}(qp:0≤q)(mp:0<M)(rp:0<r):
    kinetic q M r=(r^2+q)*((r^2+q)*r^2-M)/r^3∧
    effectiveMass q M r=4*M*q/((r^2+q)*r^3):=by
  have Q:=qSingle_nonneg qp
  let Y:=rootP (qSingle q) r
  have yp:0<Y:=AdS5CFT4.Moduli.STU.root_pos _ _
  have Bp:0<r^2+q:=by positivity
  have T:Y^6=(r^2+q)*r^4:=by
    rw [root_six rp Q];unfold P B qSingle;norm_num <;>ring
  have Z0:Z q r=(r^2+q)^2/Y^4:=by
    unfold Z
    rw [STUDC.gaugeWeight_value rp Q]
    rfl
  have SX:sqrt (X q r)=Y:=by unfold X xEF;norm_num;exact sqrt_sq yp.le
  have F0:F q M r=((r^2+q)*r^4-M*r^2)/Y^4:=by
    unfold F fEF D P B qSingle Y
    norm_num [qSingle]
    ring
  have C0:cRad q r=r/Y:=rfl
  have X0:X q r=Y^2:=by unfold X xEF;norm_num; rfl
  have E0:E q M r=2*r*sqrt (M*q)/(r^2+q)^2:=by
    unfold E ED w B qSingle
    norm_num
    ring
  unfold kinetic effectiveMass fluxH fluxD
  rw [Z0,SX,F0,C0,X0,E0]
  constructor
  · calc
      _=(r^2+q)^2*((r^2+q)*r^4-M*r^2)/(r*Y^6):=by field_simp [yp.ne',rp.ne'] <;>ring
      _=_:=by rw [T];field_simp [rp.ne',Bp.ne'] <;>ring
  · calc
      _=4*r*(sqrt (M*q))^2/Y^6:=by field_simp [yp.ne',rp.ne',Bp.ne'] <;>ring
      _=_:=by rw [T,sq_sqrt (mul_nonneg mp.le qp)];field_simp [rp.ne',Bp.ne'] <;>ring
theorem actual_zeroGauge_jet {q r:ℝ}(qp:0≤q)(rp:0<r):
    HasDerivAt (zeroGauge q) (q*r/(r^2+q)^2) r:=by
  unfold zeroGauge
  have B:=((hasDerivAt_pow 2 r).add_const q).const_mul (2:ℝ)
  have P:= ((hasDerivAt_const r q).div B (by positivity)).const_sub 1
  convert P using 1
  field_simp [show r^2+q≠0 by positivity] <;>ring
theorem actual_regular_zero_eq {q M r:ℝ}(qp:0≤q)(mp:0<M)(rp:0<r):
    kinetic q M r*deriv (zeroGauge q) r=zeroFlux q M r∧
    HasDerivAt (zeroFlux q M) (effectiveMass q M r*zeroGauge q r) r:=by
  obtain ⟨U,V⟩:=physical_vector_coefficients qp mp rp
  constructor
  · rw [U,(actual_zeroGauge_jet qp rp).deriv]
    unfold zeroFlux
    field_simp [rp.ne',show r^2+q≠0 by positivity] <;>ring
  · rw [V]
    have A:=((hasDerivAt_pow 2 r).add_const q).fun_mul (hasDerivAt_pow 2 r)
    have D:=(((hasDerivAt_const r M).div A (by positivity)).const_sub 1).const_mul q
    unfold zeroFlux zeroGauge
    convert D using 1
    norm_num
    field_simp [rp.ne',show r^2+q≠0 by positivity]
    <;>ring
theorem actual_unit_zero_source(q:ℝ):Tendsto (zeroGauge q) atTop (𝓝 1):=by
  have T:Tendsto (fun r:ℝ=>r^2+q) atTop atTop:=(tendsto_pow_atTop (by decide:2≠0)).atTop_add tendsto_const_nhds
  have H:Tendsto (fun r:ℝ=>q/(2*(r^2+q))) atTop (𝓝 0):=by
    have Z:=tendsto_inv_atTop_zero.comp T
    have Y:=Z.const_mul (q/2)
    rw [mul_zero] at Y
    apply Y.congr
    intro r;change q/2*(r^2+q)⁻¹=q/(2*(r^2+q))
    by_cases H:r^2+q=0
    · simp [H]
    · field_simp [H]
  unfold zeroGauge
  simpa using H.const_sub 1
theorem zero_horizon_factor {h x:ℝ}(hp:0<h):
    zeroGauge (h^2*x^2) h=(2+x^2)/(2*(1+x^2)):=by
  unfold zeroGauge
  field_simp [hp.ne',show 1+x^2≠0 by positivity]
  <;>ring
#print axioms physical_vector_coefficients
#print axioms actual_regular_zero_eq
end AdS5CFT4.Gauge.STUCritical
