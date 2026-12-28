import AdS5CFT4.Gauge.TensorMomentumBoundaryAbsorption
/-! Actual static finite-momentum tensor Volterra kernel. Impose
regular horizon current J(1)=0 independently of any nonzero-frequency
scattering limit. The UV-singular inner tail is integrable for every
positive radial point; its outer combination is uniformly bounded. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.BulkSound (S extn ext_cont ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open scoped Topology
def innerFn (U:S) (t:ℝ):ℂ:=extn U t/(t:ℂ)^3
def innerTail (U:S) (v:ℝ):ℂ:=∫t in v..1,innerFn U t
theorem inner_contAt (U:S) {v:ℝ} (h:0<v):ContinuousAt (innerFn U) v:=
  (ext_cont U).continuousAt.div ((Complex.continuous_ofReal.continuousAt).pow 3) (pow_ne_zero _ (ofReal_ne_zero.mpr h.ne'))
theorem inner_meas (U:S):Measurable (innerFn U):=(ext_cont U).measurable.div (Complex.continuous_ofReal.measurable.pow_const _)
theorem inner_integrable (U:S) {v:ℝ} (h:0<v) (p:v≤1):IntervalIntegrable (innerFn U) volume v 1:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le p]
  intro t ht;exact (inner_contAt U (h.trans_le ht.1)).continuousWithinAt
theorem inner_tail_d (U:S) {v:ℝ} (p:v∈Ioo (0:ℝ) 1):
    HasDerivAt (innerTail U) (-innerFn U v) v:=
  intervalIntegral.integral_hasDerivAt_left (inner_integrable U p.1 p.2.le) (inner_meas U).stronglyMeasurable.stronglyMeasurableAtFilter (inner_contAt U p.1)
theorem inverse_cube_int {v:ℝ} (h:0<v) (p:v≤1):
    (∫t in v..1,(1:ℝ)/t^3)=(1/v^2-1)/2:=by
  have D (t:ℝ) (ht:t∈uIcc v 1):HasDerivAt (fun x:ℝ=> -1/(2*x^2)) (1/t^3) t:=by
    rw [uIcc_of_le p] at ht
    have t0:0<t:=h.trans_le ht.1
    apply ((hasDerivAt_const t (-1:ℝ)).fun_div ((hasDerivAt_pow 2 t).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ t0.ne'))).congr_deriv
    field_simp [t0.ne'] <;>ring
  have C:IntervalIntegrable (fun t:ℝ=>1/t^3) volume v 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p]
    intro t ht
    exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero _ (h.trans_le ht.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D C]
  ring
theorem inner_bound (U:S) {v:ℝ} (h:0<v) (p:v≤1):
    ‖innerTail U v‖≤‖U‖*((1/v^2-1)/2):=by
  have C:IntervalIntegrable (fun t:ℝ=>‖U‖*(1/t^3)) volume v 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p]
    intro t ht
    exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero _ (h.trans_le ht.1).ne'))).continuousWithinAt
  unfold innerTail
  have A:=intervalIntegral.norm_integral_le_of_norm_le (f:=innerFn U) (μ:=volume) p
    (g:=fun t:ℝ=>‖U‖*(1/t^3)) (Filter.Eventually.of_forall fun t ht=>by
      have t0:0<t:=h.trans ht.1
      unfold innerFn;rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos t0]
      have N:‖extn U t‖≤‖U‖:=U.norm_coe_le_norm (clip t)
      calc _≤‖U‖/t^3:=div_le_div_of_nonneg_right N (by positivity)
        _=_:=by ring) C
  rw [intervalIntegral.integral_const_mul,inverse_cube_int h p] at A
  exact A
def staticDensity (U:S) (v:ℝ):ℂ:=
  if v∈Ioo (0:ℝ) 1 then (v^3/black v:ℝ)*innerTail U v else 0
theorem density_contAt (U:S) {v:ℝ} (p:v∈Ioo (0:ℝ) 1):ContinuousAt (staticDensity U) v:=by
  have B:ContinuousAt (fun t:ℝ=>t^3/black t) v:=(continuousAt_id.pow 3).div
    ((continuous_const.sub (continuous_id.pow 4)).continuousAt) (bpos ⟨p.1.le,p.2⟩).ne'
  apply ((Complex.continuous_ofReal.continuousAt.comp B).mul (inner_tail_d U p).continuousAt).congr
  filter_upwards [Ioo_mem_nhds p.1 p.2] with t ht
  unfold staticDensity;rw [if_pos ht];rfl
theorem staticDensity_meas (U:S):Measurable (staticDensity U):=by
  unfold staticDensity
  apply ContinuousOn.measurable_piecewise _ continuous_zero.continuousOn measurableSet_Ioo
  intro v p
  have B:ContinuousAt (fun t:ℝ=>t^3/black t) v:=(continuousAt_id.pow 3).div
    ((continuous_const.sub (continuous_id.pow 4)).continuousAt) (bpos ⟨p.1.le,p.2⟩).ne'
  exact ((Complex.continuous_ofReal.continuousAt.comp B).mul (inner_tail_d U p).continuousAt).continuousWithinAt
theorem density_sharp (U:S) {v:ℝ} (p:v∈Ioo (0:ℝ) 1):
    ‖staticDensity U v‖≤‖U‖*v/(2*(1+v^2)):=by
  have f:=bpos ⟨p.1.le,p.2⟩
  unfold staticDensity;rw [if_pos p,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg p.1.le _) f.le)]
  refine (mul_le_mul_of_nonneg_left (inner_bound U p.1 p.2.le) (div_nonneg (pow_nonneg p.1.le _) f.le)).trans_eq ?_
  have F:black v=(1-v^2)*(1+v^2):=by unfold black;ring
  have G:1-v^2≠0:=by have h:=pow_lt_one₀ p.1.le p.2 (by norm_num:2≠0);linarith
  rw [F];field_simp [p.1.ne',G,show 1+v^2≠0 by positivity] <;>ring
theorem density_bound (U:S) (v:ℝ):‖staticDensity U v‖≤‖U‖/2:=by
  by_cases p:v∈Ioo (0:ℝ) 1
  · refine (density_sharp U p).trans ?_
    apply (div_le_iff₀ (by positivity:0<2*(1+v^2))).mpr
    nlinarith [mul_nonneg (norm_nonneg U) (sq_nonneg v),mul_nonneg (norm_nonneg U) (sub_nonneg.mpr p.2.le)]
  · unfold staticDensity;rw [if_neg p,norm_zero];positivity
#print axioms inner_bound
#print axioms density_sharp
end AdS5CFT4.Gauge.TensorMomentum.Static
