import AdS5CFT4.Gauge.TensorZeroScatter
/-! The zero-frequency triangular optical tail is a genuine bounded
linear operator; its exact log majorant has integral one independently
of the radial width. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.Chaos.Euler (mulOp)
open scoped Topology
theorem timeAmp_add (B:Band) (U V:S) (t:ℝ):
    timeAmp B (U+V) t=timeAmp B U t+timeAmp B V t:=by unfold timeAmp;rw [amp_add,mul_add]
theorem timeAmp_smul (B:Band) (c:ℂ) (U:S) (t:ℝ):
    timeAmp B (c•U) t=c*timeAmp B U t:=by unfold timeAmp;rw [amp_smul];ring
theorem timeAmp_interval (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    IntervalIntegrable (timeAmp B U) volume t 1:=
  (timeAmp_integrable B U).mono (by rw [uIcc_of_le ht.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left ht.1) le_rfl
theorem zeroTail_add (B:Band) (U V:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    zeroTail B (U+V) t=zeroTail B U t+zeroTail B V t:=by
  unfold zeroTail tail
  simp_rw [timeAmp_add,amp_add,intervalIntegral.integral_add (timeAmp_interval B U ht) (timeAmp_interval B V ht),
    intervalIntegral.integral_add ((amp_cont B U).intervalIntegrable t 1) ((amp_cont B V).intervalIntegrable t 1)]
  ring
theorem zeroTail_smul (B:Band) (c:ℂ) (U:S) (t:ℝ):
    zeroTail B (c•U) t=c*zeroTail B U t:=by
  unfold zeroTail tail
  simp_rw [timeAmp_smul,amp_smul,intervalIntegral.integral_const_mul];ring
def zeroMap (B:Band) (U:S):S:=⟨fun t=>zeroTail B U t,continuousOn_iff_continuous_restrict.mp (zeroTail_cont B U)⟩
def zeroLinear (B:Band):S→ₗ[ℂ] S where
  toFun:=zeroMap B
  map_add' U V:=by ext t;exact zeroTail_add B U V t.property
  map_smul' c U:=by ext t;exact zeroTail_smul B c U t
theorem zeroTail_cap (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖zeroTail B U t‖≤cap B U:=by
  refine (zeroTail_bound B U ht).trans ?_
  have A:∫y in t..1,logGapBound y≤∫y in (0:ℝ)..1,logGapBound y:=by
    apply intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl _ logGap_integrable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y h;exact logGap_nonneg ⟨h.1.le,h.2⟩
  rw [logGap_integral] at A
  exact mul_le_of_le_one_right (cap_nonneg B U) A
def zeroScatterOp (B:Band):Hop:=(zeroLinear B).mkContinuous (24*width B) (fun U=>by
  apply (ContinuousMap.norm_le _ (cap_nonneg B U)).mpr;intro t;exact zeroTail_cap B U t.property)
theorem zeroScatter_norm (B:Band):‖zeroScatterOp B‖≤24*width B:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [(width_pos B).le])
  intro U;apply (ContinuousMap.norm_le _ (cap_nonneg B U)).mpr;intro t;exact zeroTail_cap B U t.property
def zeroTensorOp (k:ℝ) (B:Band):Hop:=(zeroScatterOp B).comp (mulOp (weightMap k B))
theorem zeroTensor_norm (k:ℝ) (B:Band):‖zeroTensorOp k B‖≤24*width B*(1+k^2/3):=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (zeroScatter_norm B) (kWeight_norm k B)
    (ContinuousLinearMap.opNorm_nonneg _) (by positivity [(width_pos B).le]))
def zeroBand (k:ℝ):Band:=narrow (1/(1+k^2/3)) (by positivity)
theorem zeroTensor_contract (k:ℝ):‖zeroTensorOp k (zeroBand k)‖≤1/2:=by
  have p:0<1+k^2/3:=by positivity
  have W:=narrow_bound (show 0<1/(1+k^2/3) from by positivity)
  have A:width (zeroBand k)*(1+k^2/3)≤1/100:=by
    have E:=mul_le_mul_of_nonneg_right W p.le
    have V:1/(1+k^2/3)/100*(1+k^2/3)=1/100:=by field_simp [p.ne'] <;>ring
    rw [V] at E;exact E
  exact (zeroTensor_norm k _).trans (by nlinarith)
#print axioms zeroScatter_norm
#print axioms zeroTensor_contract
end AdS5CFT4.Gauge.TensorMomentum.Static
