import AdS5CFT4.Gauge.ShearBoundaryGrowthOperator
import AdS5CFT4.Gauge.ShearComplexHorizonResolvent
import AdS5CFT4.Gauge.ShearRealJostMode
/-! Actual closed-half-plane scatter operator. The pure imaginary
q branch agrees exactly with the genuine oscillatory integral, not
an independently postulated limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open scoped Topology
def edgeScatter (B:Band) (q:ℂ):Hop:=(2*q)⁻¹•(ampTailCLM B-closedGrowthOp B q)
theorem edgeScatter_open {q:ℂ} (h:0<q.re) (B:Band):edgeScatter B q=scatterOperator B q:=by
  unfold edgeScatter scatterOperator;rw [closedGrowth_open h]
theorem ampTail_op_norm (B:Band):‖ampTailCLM B‖≤24*width B:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [(width_pos B).le])
  intro U
  apply (ContinuousMap.norm_le _ (cap_nonneg B U)).mpr
  intro t
  exact (tail_bound t.property.2 (amp_bound B U)).trans (mul_le_of_le_one_right (cap_nonneg B U) (by linarith [t.property.1]))
theorem edgeScatter_norm {q:ℂ} (h:0≤q.re) (B:Band):‖edgeScatter B q‖≤24*width B/‖q‖:=by
  unfold edgeScatter
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [norm_inv,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have N:‖ampTailCLM B-closedGrowthOp B q‖≤24*width B+24*width B:=by
    have E:ampTailCLM B-closedGrowthOp B q=ampTailCLM B+(-closedGrowthOp B q):=by
      ext U t;change ampTailCLM B U t-closedGrowthOp B q U t=ampTailCLM B U t+ -closedGrowthOp B q U t;ring
    rw [E]
    apply (ContinuousLinearMap.opNorm_add_le _ _).trans
    rw [ContinuousLinearMap.opNorm_neg]
    exact add_le_add (ampTail_op_norm B) (closedGrowth_norm h B)
  refine (mul_le_mul_of_nonneg_left N (inv_nonneg.mpr (by positivity))).trans_eq ?_
  rw [mul_inv_rev];ring
theorem edgeScatter_eval {q:ℂ} (h:0≤q.re) (B:Band) (U:S) (t:Seg):
    edgeScatter B q U t=scatterC q B U t:=by
  unfold edgeScatter closedGrowthOp;rw [dif_pos h]
  change (2*q)⁻¹*(tail (amp B U) t-growTailC q B U t)=scatterC q B U t
  unfold scatterC;ring
theorem grow_to_phase (ω:ℝ) (B:Band) (t:ℝ):
    growC (-I*(ω:ℂ)) B t=RealFrequency.phase (-2*ω) B t:=by
  unfold growC RealFrequency.phase;congr 1;push_cast;ring
theorem decay_to_phase (ω:ℝ) (B:Band) {t:ℝ} (h:t<1):
    decayC (-I*(ω:ℂ)) B t=RealFrequency.phase (2*ω) B t:=by
  unfold decayC RealFrequency.phase;rw [if_pos h];congr 1;push_cast;ring
theorem edgeGrowth_real (ω:ℝ) (B:Band) (U:S) {t:ℝ} (ht:t≤1):
    growTailC (-I*(ω:ℂ)) B U t=RealFrequency.phase (-2*ω) B t*tail (osc (2*ω) B U) t:=by
  unfold growTailC;rw [grow_to_phase]
  congr 1
  unfold tail
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro y p;unfold dAmpC osc;rw [decay_to_phase _ _ p.2]
theorem scatter_boundary_real {ω:ℝ} (h:0<ω) (B:Band) (U:S) (t:Seg):
    edgeScatter B (-I*(ω:ℂ)) U t=scatter ω B U t:=by
  have p:0≤(-I*(ω:ℂ)).re:=by simp [Complex.mul_re]
  rw [edgeScatter_eval p,show scatterC (-I*(ω:ℂ)) B U t=
    (tail (amp B U) t-RealFrequency.phase (-2*ω) B t*tail (osc (2*ω) B U) t)/(2*(-I*(ω:ℂ))) by unfold scatterC;rw [edgeGrowth_real ω B U t.property.2]]
  unfold scatter;field_simp [I_ne_zero,ofReal_ne_zero.mpr h.ne'] <;>ring
theorem edgeScatter_change {q z:ℂ} (hq:0≤q.re) (hz:0≤z.re) (B:Band):
    ‖edgeScatter B q-edgeScatter B z‖≤‖(2*q)⁻¹‖*‖closedGrowthOp B q-closedGrowthOp B z‖+
      ‖(2*q)⁻¹-(2*z)⁻¹‖*‖ampTailCLM B-closedGrowthOp B z‖:=by
  have E:edgeScatter B q-edgeScatter B z=
      (2*q)⁻¹•(closedGrowthOp B z-closedGrowthOp B q)+((2*q)⁻¹-(2*z)⁻¹)•(ampTailCLM B-closedGrowthOp B z):=by
    unfold edgeScatter
    ext U t
    change (2*q)⁻¹*(ampTailCLM B U t-closedGrowthOp B q U t)-(2*z)⁻¹*(ampTailCLM B U t-closedGrowthOp B z U t)=
       (2*q)⁻¹*(closedGrowthOp B z U t-closedGrowthOp B q U t)+((2*q)⁻¹-(2*z)⁻¹)*(ampTailCLM B U t-closedGrowthOp B z U t)
    ring
  rw [E]
  apply (ContinuousLinearMap.opNorm_add_le _ _).trans
  apply add_le_add
  · refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    have E:closedGrowthOp B z-closedGrowthOp B q= -(closedGrowthOp B q-closedGrowthOp B z):=by
      ext U t;change closedGrowthOp B z U t-closedGrowthOp B q U t= -(closedGrowthOp B q U t-closedGrowthOp B z U t);ring
    rw [E,ContinuousLinearMap.opNorm_neg]
  · exact ContinuousLinearMap.opNorm_smul_le _ _
theorem edgeScatter_norm_cont {z:ℂ} (hz:0≤z.re) (nz:z≠0) (B:Band):
    Tendsto (fun q=>‖edgeScatter B q-edgeScatter B z‖) (𝓝[{q:ℂ|0≤q.re}] z) (𝓝 0):=by
  have S:ContinuousAt (fun q:ℂ=>(2*q)⁻¹) z:=(continuous_const.mul continuous_id).continuousAt.inv₀ (mul_ne_zero (by norm_num) nz)
  have V:=S.norm.tendsto.mono_left (nhdsWithin_le_nhds (s:={q:ℂ|0≤q.re}))
  have C:ContinuousAt (fun q:ℂ=>‖(2*q)⁻¹-(2*z)⁻¹‖) z:=(S.sub continuousAt_const).norm
  have D:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:={q:ℂ|0≤q.re}))
  simp only [sub_self,norm_zero] at D
  have L:=((V.mul (closedGrowth_norm_cont hz B)).add (D.const_mul (‖ampTailCLM B-closedGrowthOp B z‖)))
  simp only [mul_zero,zero_mul,add_zero] at L
  apply squeeze_zero' _ _ L
  · exact Eventually.of_forall fun _=>ContinuousLinearMap.opNorm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with q hq
    refine (edgeScatter_change hq hz B).trans_eq ?_
    ring
#print axioms scatter_boundary_real
#print axioms edgeScatter_norm_cont
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

