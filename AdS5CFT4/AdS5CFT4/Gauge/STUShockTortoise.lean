import AdS5CFT4.Gauge.STUShockFactor
/-! The singular part of the physical unequal-charge STU tortoise primitive
is subtracted before integrating. A true removable divided difference, not
a guessed horizon expansion, yields the regular C¹ Kruskal coordinate. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUShock
open Real Set Filter MeasureTheory AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUTensor
open scoped Topology Interval
def inverseFactor(Q:Charge)(L h r:ℝ):ℝ:=1/radialFactor Q L h r
def regularKernel(Q:Charge)(L h:ℝ):ℝ→ℝ:=
  Function.update (fun r=>(inverseFactor Q L h r-inverseFactor Q L h h)/(r-h)) h
    (deriv (inverseFactor Q L h) h)
def regularPart(Q:Charge)(L h r:ℝ):ℝ:=∫x in h..r,regularKernel Q L h x
def tortoise(Q:Charge)(L h r:ℝ):ℝ:=log (r-h)/(2*kappa Q L h)+regularPart Q L h r
theorem inverse_diff {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q L h)(hr:h≤r):
    DifferentiableAt ℝ (inverseFactor Q L h) r:=by
  unfold inverseFactor
  exact (differentiableAt_const (c := (1:ℝ))).div (radial_diff lp (hp.trans_le hr) qp) (factor_pos lp hp qp tp hr).ne'
theorem kernel_cont {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q L h)(hr:h≤r):
    ContinuousAt (regularKernel Q L h) r:=by
  rcases eq_or_lt_of_le hr with eq|lt
  · subst r;exact (inverse_diff lp hp qp tp le_rfl).hasDerivAt.continuousAt_div
  · unfold regularKernel
    rw [continuousAt_update_of_ne lt.ne']
    exact (((inverse_diff lp hp qp tp lt.le).continuousAt.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr lt.ne'))
theorem kernel_measurable(Q:Charge)(L h:ℝ):Measurable (regularKernel Q L h):=by
  have J:Measurable (fun r=>(inverseFactor Q L h r-inverseFactor Q L h h)/(r-h)):=by
    unfold inverseFactor radialFactor rs rootP P B
    fun_prop
  have E:regularKernel Q L h=(fun x=>if x=h then deriv (inverseFactor Q L h) h else (inverseFactor Q L h x-inverseFactor Q L h h)/(x-h)):=by
    funext x;by_cases hx:x=h
    · subst x;simp [regularKernel]
    · simp [regularKernel, Function.update_of_ne hx,hx]
  rw [E]
  exact Measurable.ite (measurableSet_singleton h) measurable_const J
theorem true_regular_strict {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q L h)(hr:h≤r):
    HasStrictDerivAt (regularPart Q L h) (regularKernel Q L h r) r:=by
  have C:ContinuousOn (regularKernel Q L h) (Icc h r):=fun x hx=>(kernel_cont lp hp qp tp hx.1).continuousWithinAt
  have J:IntervalIntegrable (regularKernel Q L h) volume h r:=by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hr]
  exact intervalIntegral.integral_hasStrictDerivAt_right J
    (kernel_measurable Q L h).stronglyMeasurable.stronglyMeasurableAtFilter (kernel_cont lp hp qp tp hr)
theorem true_tortoise_jet {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q L h)(hr:h<r):
    HasDerivAt (tortoise Q L h) (cEF Q r/fEF Q (horizonM Q h) L r) r:=by
  have K:=kappa_pos lp hp qp tp
  have fac:=factor_pos lp hp qp tp hr.le
  have Cpos:0<cEF Q r:=by unfold cEF;positivity [root_pos Q r,hp.trans hr]
  have E:=lapse_factor (Q:=Q) lp hp (hp.trans hr)
  have Fpos:0<fEF Q (horizonM Q h) L r:=by
    rw [←div_mul_cancel₀ (fEF Q (horizonM Q h) L r) Cpos.ne',E]
    positivity
  have D:=((Real.hasDerivAt_log (sub_pos.mpr hr).ne').comp r ((hasDerivAt_id' r).sub_const h)).div_const (2*kappa Q L h)
  apply (D.fun_add (true_regular_strict lp hp qp tp hr.le).hasDerivAt).congr_deriv
  unfold regularKernel
  rw [Function.update_of_ne hr.ne']
  unfold inverseFactor
  rw [factor_horizon lp hp qp]
  calc
    _ = 1/((r-h)*radialFactor Q L h r):=by field_simp [K.ne',fac.ne',(sub_pos.mpr hr).ne'] <;>ring
    _ = _ :=by rw [←E];field_simp [Cpos.ne',Fpos.ne'] <;>ring
theorem regular_at_horizon(Q:Charge)(L h:ℝ):regularPart Q L h h=0:=by simp [regularPart]
#print axioms true_regular_strict
#print axioms true_tortoise_jet
end AdS5CFT4.Gauge.STUShock
