import AdS5CFT4.Gauge.STUCriticalZeroMode
/-! Actual spectral flux of the single-charge dynamic vector including
the Einstein-induced real screening mass. The Kubo horizon amplitude
is normalized by the static unit-source solution. A family of fully
matched small-frequency ingoing solutions continuous in the horizon
amplitude is explicit input here, not silently inferred from the
static ODE. Drude delta is not part of this regular conductivity. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter Set MeasureTheory AdS5CFT4.Moduli.STU
open scoped Topology
def alpha(q r:ℝ):ℝ:=fluxH (Z q r) (X q r)
structure Mode(q M h ω:ℝ) where
  u:ℝ→ℝ
  v:ℝ→ℝ
  du:ℝ→ℝ
  dv:ℝ→ℝ
  uj:∀r≥h,HasDerivAt u (du r) r
  vj:∀r≥h,HasDerivAt v (dv r) r
  jR:∀r≥h,HasDerivAt (fun s=>kinetic q M s*du s+ω*alpha q s*v s)
    (effectiveMass q M r*u r-ω*alpha q r*dv r) r
  jI:∀r≥h,HasDerivAt (fun s=>kinetic q M s*dv s-ω*alpha q s*u s)
    (effectiveMass q M r*v r+ω*alpha q r*du r) r
def power {q M h ω:ℝ}(a:Mode q M h ω)(r:ℝ):ℝ:=
    a.u r*(kinetic q M r*a.dv r-ω*alpha q r*a.u r)-
    a.v r*(kinetic q M r*a.du r+ω*alpha q r*a.v r)
theorem actual_power_deriv {q M h ω r:ℝ}(a:Mode q M h ω)(hr:h≤r):
    HasDerivAt (power a) 0 r:=by
  unfold power
  apply (((a.uj r hr).fun_mul (a.jI r hr)).fun_sub ((a.vj r hr).fun_mul (a.jR r hr))).congr_deriv
  ring
theorem actual_horizon_power {q M h ω r:ℝ}(a:Mode q M h ω)(hr:h≤r)(K:kinetic q M h=0):
    power a r= -ω*alpha q h*(a.u h^2+a.v h^2):=by
  have H:power a r=power a h:=by
    have Q:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=h) (b:=r) (f:=power a) (f':=fun _=>0)
      (fun t ht=>actual_power_deriv a (by rw [uIcc_of_le hr] at ht;exact ht.1)) intervalIntegrable_const
    simpa using (sub_eq_zero.mp (by simpa using Q.symm):power a r=power a h)
  rw [H]
  unfold power
  rw [K]
  ring
theorem actual_horizon_kinetic {h x:ℝ}(hp:0<h):
    kinetic (h^2*x^2) (h^4*(1+x^2)) h=0:=by
  have M:0<h^4*(1+x^2):=by positivity
  rw [(physical_vector_coefficients (by positivity:0≤h^2*x^2) M hp).1]
  ring_nf
def sigmaQ(G h x:ℝ):ℝ:=h*(2+x^2)^2/(64*π*G*root x)
theorem horizon_amplitude_thermo {h x G:ℝ}(hp:0<h)(xp:0<x)(gp:0<G):
    zeroGauge (h^2*x^2) h=temp h x*entropy G h x/(4*energy G h x/3):=by
  rw [zero_horizon_factor hp]
  unfold temp entropy energy
  field_simp [hp.ne',gp.ne',(root_pos x).ne',pi_ne_zero,show 1+x^2≠0 by positivity]
  <;>ring
theorem actual_horizon_alpha {h x:ℝ}(hp:0<h)(xp:0<x):
    alpha (h^2*x^2) h=h*(1+x^2)*root x:=by
  have Q:=qSingle_nonneg (show 0≤h^2*x^2 by positivity)
  have CO:qSingle (h^2*x^2)=oneCharge h x:=rfl
  unfold alpha fluxH Z X
  rw [STUDC.gaugeWeight_value hp Q,STUDC.spatial_root (by norm_num:0<(1:ℝ))]
  norm_num
  have P:0<rootP (qSingle (h^2*x^2)) h:=AdS5CFT4.Moduli.STU.root_pos _ _
  have Y:rootP (qSingle (h^2*x^2)) h^3=h^3*root x:=by rw [CO,root_three hp (single_positive h x),(single_horizon hp xp).2.1]
  have B:B (qSingle (h^2*x^2)) h 0=h^2*(1+x^2):=by unfold B qSingle;norm_num;ring
  rw [B]
  calc
    _= (h^2*(1+x^2))^2/(rootP (qSingle (h^2*x^2)) h^3):=by field_simp [P.ne'] <;>ring
    _=_:=by
      rw [Y]
      field_simp [hp.ne',(root_pos x).ne']
      rw [show root x^2=1+x^2 from sq_sqrt (by positivity)]
      try ring
theorem actual_regular_DC_coefficient {h x G:ℝ}(hp:0<h)(xp:0<x)(gp:0<G):
    alpha (h^2*x^2) h/(16*π*G)*(zeroGauge (h^2*x^2) h)^2=sigmaQ G h x:=by
  rw [actual_horizon_alpha hp xp,zero_horizon_factor hp]
  unfold sigmaQ
  field_simp [gp.ne',pi_ne_zero,(root_pos x).ne',show 1+x^2≠0 by positivity]
  rw [show root x^2=1+x^2 from sq_sqrt (by positivity)]
  <;>ring
theorem physical_Kubo_limit {h x G:ℝ}(hp:0<h)(xp:0<x)(gp:0<G)
    (a:(ω:ℝ)→Mode (h^2*x^2) (h^4*(1+x^2)) h ω)
    (U:Tendsto (fun ω=>(a ω).u h) (𝓝[≠] 0) (𝓝 (zeroGauge (h^2*x^2) h)))
    (V:Tendsto (fun ω=>(a ω).v h) (𝓝[≠] 0) (𝓝 0)):
    ∀r≥h,Tendsto (fun ω=> -power (a ω) r/(16*π*G*ω)) (𝓝[≠] (0:ℝ)) (𝓝 (sigmaQ G h x)):=by
  intro r hr
  have K:=actual_horizon_kinetic hp (x:=x)
  have T:=((U.pow 2).add (V.pow 2)).const_mul (alpha (h^2*x^2) h/(16*π*G))
  norm_num at T
  rw [actual_regular_DC_coefficient hp xp gp] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with ω en
  have N:ω≠0:=en
  rw [actual_horizon_power (a ω) hr K]
  field_simp [N,gp.ne',pi_ne_zero]
  <;>ring
#print axioms actual_horizon_power
#print axioms actual_regular_DC_coefficient
#print axioms physical_Kubo_limit
end AdS5CFT4.Gauge.STUCritical
