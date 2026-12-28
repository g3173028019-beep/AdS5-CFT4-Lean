import AdS5CFT4.Gauge.RNVectorEquation

/-! # Lift the compact RN5 response back to original EF potentials and flux
The metric shift is reconstructed with zero boundary metric source.
The Maxwell flux uses the metric/electric variation computed before any
elimination. Its charge contribution is retained and the true, dimensionful
Maxwell equation recovered with the independent RN5 solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.Hot
open Complex Set Filter MeasureTheory AdS5CFT4.Moduli Black Charge
open scoped Topology
def geometry (L H a:ℝ) (hL:0<L) (hH:0<H) (ht:0<Tcharged L H a):Params where
  k:=a^2*L^2/(3*H^6)
  lo:=by positivity
  hi:=by rw [div_lt_iff₀ (by positivity)];linarith [((temperature_range hL hH a).1.mp ht)]

theorem lapse_chart {L H r a:ℝ} (hL:0<L) (hH:0<H) (ht:0<Tcharged L H a) (pr:0<r):
    blackF L (horizonM L H a) a r=r^2/L^2*h (geometry L H a hL hH ht) (H/r) ∧
    U (geometry L H a hL hH ht) 1=zeroGauge (horizonM L H a) a H:=by
  constructor
  · unfold blackF horizonM h geometry;field_simp [hL.ne',hH.ne',pr.ne'] <;> ring
  · have d:0<3*H^6+a^2*L^2:=by positivity
    have m:0<horizonM L H a:=by unfold horizonM;positivity
    unfold U beta geometry zeroGauge screen;dsimp
    field_simp [hL.ne',hH.ne',m.ne',d.ne'];unfold horizonM;field_simp [hL.ne',hH.ne'] <;> ring
def shift (p:Params) (L H a:ℝ) (l:ℂ) (x:ℝ):=
  (2*a*L^2/H^4:ℝ)*(∫t in (0:ℝ)..x,(t:ℂ)^3*A p l t)
def freq (L H:ℝ) (l:ℂ):=(H:ℂ)*l/(L:ℂ)^2
def potential (p:Params) (H:ℝ) (l:ℂ) (r:ℝ):=A p l (H/r)
def metricShift (p:Params) (L H a:ℝ) (l:ℂ) (r:ℝ):=shift p L H a l (H/r)
def electricCurrent (p:Params) (L H G a:ℝ) (l:ℂ) (r:ℝ):= -(L/(16*Real.pi*G):ℝ)*
  (((r/L:ℝ):ℂ)*(freq L H l*potential p H l r+(blackF L (horizonM L H a) a r:ℂ)*deriv (potential p H l) r)+
     (2*a/L^3:ℝ)*metricShift p L H a l r)
theorem drv_x (H:ℝ) {r:ℝ} (hr:0<r):HasDerivAt (fun z:ℝ=>H/z) (-H/r^2) r:=by
  apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv;ring
theorem original_A (p:Params) (H:ℝ) (l:ℂ) {r:ℝ} (hr:0<r):
    HasDerivAt (potential p H l) (((-H/r^2:ℝ):ℂ)*dA p l (H/r)) r:=by
  exact (potential_deriv p l _).scomp r (drv_x H hr)
theorem shift_deriv (p:Params) (L H a:ℝ) (l:ℂ) (x:ℝ):
    HasDerivAt (shift p L H a l) (((2*a*L^2/H^4:ℝ):ℂ)*(x:ℂ)^3*A p l x) x:=by
  have c:Continuous (fun t:ℝ=>(t:ℂ)^3*A p l t):=(continuous_ofReal.pow 3).mul (continuous_iff_continuousAt.mpr (fun t=>(potential_deriv p l t).continuousAt))
  have d:=intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=x) (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter ..) c.continuousAt
  apply (d.const_mul ((2*a*L^2/H^4:ℝ):ℂ)).congr_deriv;ring
theorem metric_Einstein (p:Params) {L H:ℝ} (hH:0<H) (a:ℝ) (l:ℂ) {r:ℝ} (pr:0<r):
    HasDerivAt (metricShift p L H a l) (-2*(a:ℂ)*(L:ℂ)^2*potential p H l r/(r:ℂ)^5) r:=by
  apply ((shift_deriv p L H a l _).scomp r (drv_x H pr)).congr_deriv
  unfold potential;simp only [Complex.real_smul];push_cast
  field_simp [ofReal_ne_zero.mpr pr.ne',ofReal_ne_zero.mpr hH.ne'] <;> ring

theorem metric_UV (p:Params) (L H a:ℝ) (l:ℂ):Tendsto (metricShift p L H a l) atTop (𝓝 0):=by
  have x:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have d:=(shift_deriv p L H a l 0).continuousAt.tendsto.comp x
  have e:shift p L H a l 0=0:=by simp [shift]
  rw [e] at d;exact d
theorem original_readout {L H G a r:ℝ} (hL:0<L) (hH:0<H) (ht:0<Tcharged L H a)
    (hr:H≤r) {l:ℂ} (hg:good (geometry L H a hL hH ht) l):
    let p:=geometry L H a hL hH ht
    electricCurrent p L H G a l r=(L/(16*Real.pi*G):ℝ)*
      (((H^2/L^3:ℝ):ℂ)*K p l (H/r)-(2*a/L^3:ℝ)*metricShift p L H a l r):=by
  intro p
  have pr:=hH.trans_le hr
  let x:ShearVolterra.Seg:=⟨H/r,(div_pos hH pr).le,(div_le_one pr).mpr hr⟩
  have q:=flux_eq p hg x (div_pos hH pr)
  rw [electricCurrent,(original_A p H l pr).deriv,(lapse_chart hL hH ht pr).1]
  change K p l (H/r)=_ at q
  rw [q];unfold potential freq;dsimp only [x];push_cast
  field_simp [ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr hH.ne',ofReal_ne_zero.mpr pr.ne'] <;> ring
#print axioms metric_Einstein
#print axioms original_readout
end AdS5CFT4.Gauge.RNVector.Hot
