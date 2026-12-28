import AdS5CFT4.Gauge.TensorStaticKernel
/-! Bounded static source-to-horizon Green operator on the true
compactified interval. The integral law solves the original canonical
static rows, not a formal derivative in k². -/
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
theorem staticDensity_add (U V:S) (s:ℝ):staticDensity (U+V) s=staticDensity U s+staticDensity V s:=by
  by_cases h:s∈Ioo (0:ℝ) 1
  · unfold staticDensity;rw [if_pos h,if_pos h,if_pos h]
    have A:innerTail (U+V) s=innerTail U s+innerTail V s:=by
      unfold innerTail
      have E:(fun t=>innerFn (U+V) t)=(fun t=>innerFn U t+innerFn V t):=by
        funext t;unfold innerFn extn
        change (U (clip t)+V (clip t))/(t:ℂ)^3=_
        ring
      rw [E,intervalIntegral.integral_add (inner_integrable U h.1 h.2.le) (inner_integrable V h.1 h.2.le)]
    rw [A,mul_add]
  · simp [staticDensity,h]
theorem staticDensity_smul (c:ℂ) (U:S) (s:ℝ):staticDensity (c•U) s=c*staticDensity U s:=by
  by_cases h:s∈Ioo (0:ℝ) 1
  · unfold staticDensity;rw [if_pos h,if_pos h]
    have A:innerTail (c•U) s=c*innerTail U s:=by
      unfold innerTail
      have E:(fun t=>innerFn (c•U) t)=(fun t=>c*innerFn U t):=by
        funext t;unfold innerFn extn
        change (c*U (clip t))/(t:ℂ)^3=_
        ring
      rw [E,intervalIntegral.integral_const_mul]
    rw [A];ring
  · simp [staticDensity,h]
def accumulated (U:S) (s:ℝ):ℂ:=∫t in (0:ℝ)..s,staticDensity U t
theorem accumulated_cont (U:S):ContinuousOn (accumulated U) (Icc (0:ℝ) 1):=by
  rw [←uIcc_of_le zero_le_one]
  exact intervalIntegral.continuousOn_primitive_interval (bounded_integrable (staticDensity_meas U) (density_bound U) 0 1)
def staticMap (U:S):S:=⟨fun t=>accumulated U t,continuousOn_iff_continuous_restrict.mp (accumulated_cont U)⟩
def staticLinear:S→ₗ[ℂ] S where
  toFun:=staticMap
  map_add' U V:=by
    ext t;change accumulated (U+V) t=accumulated U t+accumulated V t
    unfold accumulated;simp_rw [staticDensity_add]
    exact intervalIntegral.integral_add (bounded_interval (staticDensity_meas U) (density_bound U) ..) (bounded_interval (staticDensity_meas V) (density_bound V) ..)
  map_smul' c U:=by
    ext t;change accumulated (c•U) t=c*accumulated U t
    unfold accumulated;simp_rw [staticDensity_smul,intervalIntegral.integral_const_mul]
theorem accumulated_bound (U:S) {s:ℝ} (h:s∈Icc (0:ℝ) 1):‖accumulated U s‖≤‖U‖/2:=by
  have A:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=s) (f:=staticDensity U) (fun x _=>density_bound U x)
  rw [sub_zero,abs_of_nonneg h.1] at A
  exact A.trans (mul_le_of_le_one_right (by positivity) h.2)
def staticOp:Hop:=staticLinear.mkContinuous (1/2) (fun U=>by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t;change ‖accumulated U t‖≤_
  simpa only [div_eq_mul_inv,mul_comm,one_mul] using accumulated_bound U t.property)
theorem staticOp_norm : ‖staticOp‖≤1/2:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun U=>by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t;change ‖accumulated U t‖≤_
  simpa only [div_eq_mul_inv,mul_comm,one_mul] using accumulated_bound U t.property)
theorem accumulated_d (U:S) {s:ℝ} (h:s∈Ioo (0:ℝ) 1):
    HasDerivAt (accumulated U) (staticDensity U s) s:=
  intervalIntegral.integral_hasDerivAt_right (bounded_interval (staticDensity_meas U) (density_bound U) ..)
    (staticDensity_meas U).stronglyMeasurable.stronglyMeasurableAtFilter (density_contAt U h)
theorem accumulated_small (U:S) {s:ℝ} (h:s∈Icc (0:ℝ) 1):
    ‖accumulated U s‖≤‖U‖*s^2/4:=by
  unfold accumulated
  have C:IntervalIntegrable (fun t:ℝ=>‖U‖*t/2) volume 0 s:=((continuous_const.mul continuous_id).div_const _).intervalIntegrable ..
  have H:=intervalIntegral.norm_integral_le_of_norm_le (f:=staticDensity U) (μ:=volume) h.1
    (g:=fun t:ℝ=>‖U‖*t/2) (Filter.Eventually.of_forall fun t ht=>by
      have t0:0<t:=ht.1
      have t1:t≤1:=ht.2.trans h.2
      by_cases p:t<1
      · refine (density_sharp U ⟨t0,p⟩).trans ?_
        apply (div_le_iff₀ (by positivity:0<2*(1+t^2))).mpr
        nlinarith [mul_nonneg (mul_nonneg (norm_nonneg U) t0.le) (sq_nonneg t)]
      · have q:¬t∈Ioo (0:ℝ) 1:=fun e=>p e.2
        unfold staticDensity;rw [if_neg q,norm_zero];positivity) C
  rw [show (fun t:ℝ=>‖U‖*t/2)=(fun t:ℝ=>(‖U‖/2)*t) by funext t;ring,
      intervalIntegral.integral_const_mul,integral_id] at H
  convert H using 1 <;>ring
#print axioms staticOp_norm
#print axioms accumulated_small
end AdS5CFT4.Gauge.TensorMomentum.Static
