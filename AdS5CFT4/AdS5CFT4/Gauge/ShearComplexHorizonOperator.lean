import Mathlib.Analysis.Asymptotics.TVS
import AdS5CFT4.Gauge.ShearComplexTailDerivative
import Mathlib.Analysis.Complex.CauchyIntegral
/-! Actual complex horizon tail as a bounded linear operator on the
compact-band Banach space. The uniform Taylor estimate becomes
differentiability in OPERATOR norm, hence genuine Banach-valued
holomorphy throughout Re q>0 for every FIXED band B. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn)
open scoped Topology Asymptotics
abbrev Hop:=S→L[ℂ] S
theorem amp_add (B:Band) (U V:S) (t:ℝ):amp B (U+V) t=amp B U t+amp B V t:=by
  unfold amp extn
  change (dens B t:ℂ)*(U (AdS5CFT4.Gauge.ShearVolterra.clip t)+V (AdS5CFT4.Gauge.ShearVolterra.clip t))=_;ring
theorem amp_smul (B:Band) (c:ℂ) (U:S) (t:ℝ):amp B (c•U) t=c*amp B U t:=by
  unfold amp extn
  change (dens B t:ℂ)*(c*U (AdS5CFT4.Gauge.ShearVolterra.clip t))=_;ring
theorem growTail_add {q:ℂ} (h:0<q.re) (B:Band) (U V:S) (t:ℝ):
    growTailC q B (U+V) t=growTailC q B U t+growTailC q B V t:=by
  have D:=dAmpC_tail_sub h B (U+V) V t
  rw [add_sub_cancel_right] at D
  have E:= (eq_sub_iff_add_eq.mp D).symm
  unfold growTailC;rw [E,mul_add]
theorem growTail_smul {q:ℂ} (h:0<q.re) (B:Band) (U:S) (c:ℂ) (t:ℝ):
    growTailC q B (c•U) t=c*growTailC q B U t:=by
  have A:(fun y=>dAmpC q B (c•U) y)=fun y=>c*dAmpC q B U y:=by
    funext y;unfold dAmpC;rw [amp_smul];ring
  unfold growTailC tail;rw [A,intervalIntegral.integral_const_mul];ring
theorem derivative_integrable {q:ℂ} (h:0<q.re) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    IntervalIntegrable (fun y=>kernelDerivative q B t y*amp B U y) volume t 1:=by
  have M:Measurable (fun y=>kernelDerivative q B t y*amp B U y):=(kernelDerivative_meas q B t).mul (amp_cont B U).measurable
  have N:IntegrableOn (fun _ :ℝ=>cap B U/q.re) (Ioc t 1):=integrableOn_const (measure_Ioc_lt_top.ne)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
  apply N.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y p
  have hy:y∈Icc (0:ℝ) 1:=⟨ht.1.trans p.1.le,p.2⟩
  rw [norm_mul]
  calc _≤(1/q.re)*cap B U:=mul_le_mul (derivative_kernel_bound h B ht hy p.1.le) (amp_bound B U y) (norm_nonneg _) (one_div_nonneg.mpr h.le)
    _=_:=by ring
theorem derivativeTail_add {q:ℂ} (h:0<q.re) (B:Band) (U V:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    derivativeTail q B (U+V) t=derivativeTail q B U t+derivativeTail q B V t:=by
  unfold derivativeTail;simp_rw [amp_add,mul_add]
  exact intervalIntegral.integral_add (derivative_integrable h B U ht) (derivative_integrable h B V ht)
theorem derivativeTail_smul (q:ℂ) (B:Band) (U:S) (c:ℂ) (t:ℝ):
    derivativeTail q B (c•U) t=c*derivativeTail q B U t:=by
  unfold derivativeTail;simp_rw [amp_smul]
  have E:(fun y=>kernelDerivative q B t y*(c*amp B U y))=fun y=>c*(kernelDerivative q B t y*amp B U y):=by funext y;ring
  rw [E,intervalIntegral.integral_const_mul]
def growLinear (q:ℂ) (p:0<q.re) (B:Band):S→ₗ[ℂ] S where
  toFun U:=growMap q p B U
  map_add' U V:=by ext t;exact growTail_add p B U V t
  map_smul' c U:=by ext t;exact growTail_smul p B U c t
def growDLinear (q:ℂ) (p:0<q.re) (B:Band):S→ₗ[ℂ] S where
  toFun U:=growDmap q p B U
  map_add' U V:=by ext t;exact derivativeTail_add p B U V t.property
  map_smul' c U:=by ext t;exact derivativeTail_smul q B U c t
theorem growMap_norm {q:ℂ} (p:0<q.re) (B:Band) (U:S):‖growMap q p B U‖≤24*width B*‖U‖:=by
  apply (ContinuousMap.norm_le _ (cap_nonneg B U)).mpr
  intro t
  exact (growTailC_bound p B U t.property).trans (mul_le_of_le_one_right (cap_nonneg B U) (by linarith [t.property.1]))
theorem growDMap_norm {q:ℂ} (p:0<q.re) (B:Band) (U:S):‖growDmap q p B U‖≤(24*width B/q.re)*‖U‖:=by
  have e:(24*width B/q.re)*‖U‖=cap B U/q.re:=by unfold cap;ring
  rw [e]
  apply (ContinuousMap.norm_le _ (div_nonneg (cap_nonneg B U) p.le)).mpr
  intro t;exact (derivativeTail_bound p B U t.property).trans (mul_le_of_le_one_right (div_nonneg (cap_nonneg B U) p.le) (by linarith [t.property.1]))
def growCLM (q:ℂ) (p:0<q.re) (B:Band):Hop:=(growLinear q p B).mkContinuous (24*width B) (growMap_norm p B)
def growDCLM (q:ℂ) (p:0<q.re) (B:Band):Hop:=(growDLinear q p B).mkContinuous (24*width B/q.re) (growDMap_norm p B)
def growOperator (B:Band) (q:ℂ):Hop:=if h:0<q.re then growCLM q h B else 0
theorem grow_op_taylor {q h:ℂ} (p:0<q.re) (z:‖h‖≤q.re/2) (B:Band):
    ‖growOperator B (q+h)-growOperator B q-h•growDCLM q p B‖≤(24/(q.re)^2*24*width B)*‖h‖^2:=by
  unfold growOperator
  rw [dif_pos (re_add_pos_of_small p z),dif_pos p]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [(width_pos B).le])
  intro U
  change ‖growMap (q+h) (re_add_pos_of_small p z) B U-growMap q p B U-h•growDmap q p B U‖≤_
  refine (grow_map_taylor p z B U).trans ?_
  unfold cap;ring_nf;exact le_rfl
theorem bounded_topology_tendsto {f:ℂ→Hop} {q:ℂ}
    (N:Tendsto (fun z=>‖f z‖) (𝓝 q) (𝓝 0)):Tendsto f (𝓝 q) (𝓝 0):=by
  have H:=ContinuousLinearMap.hasBasis_nhds_zero_of_basis (σ:=RingHom.id ℂ) (E:=S) (F:=S) (Metric.nhds_basis_ball (x:=(0:S)))
  apply H.tendsto_right_iff.mpr
  intro x hx
  rcases x with ⟨U,ε⟩
  obtain ⟨m,M⟩:=(NormedSpace.isVonNBounded_iff' ℂ).mp hx.1
  have ep:0<ε:=hx.2
  have c:0<(|m| + 1):=by positivity
  filter_upwards [N.eventually (Iio_mem_nhds (div_pos ep c))] with z hz
  intro u hu
  change dist (f z u) 0<ε
  rw [dist_zero_right]
  have b:‖u‖≤(|m| + 1):=(M u hu).trans (by linarith [le_abs_self m])
  calc _≤‖f z‖*‖u‖:=ContinuousLinearMap.le_opNorm _ _
    _≤‖f z‖*((|m| + 1)):=mul_le_mul_of_nonneg_left b (ContinuousLinearMap.opNorm_nonneg _ )
    _<ε:=(lt_div_iff₀ c).mp hz
set_option backward.isDefEq.respectTransparency false in
theorem grow_operator_deriv {q:ℂ} (p:0<q.re) (B:Band):
    HasDerivAt (growOperator B) (growDCLM q p B) q:=by
  letI : TopologicalSpace Hop := ContinuousLinearMap.topologicalSpace
  apply hasDerivAt_iff_hasFDerivAt.mpr
  apply HasFDerivAt.of_isLittleOTVS
  change (fun z=>growOperator B z-growOperator B q-(z-q)•growDCLM q p B) =o[ℂ;𝓝 q] (fun z=>z-q)
  have Z:∀ᶠ z:ℂ in 𝓝 q,z-q=0→growOperator B z-growOperator B q-(z-q)•growDCLM q p B=0:=by
    filter_upwards with z e
    have zq:=sub_eq_zero.mp e;subst z
    ext U t; simp
  apply (Asymptotics.isLittleOTVS_iff_tendsto_inv_smul (𝕜:=ℂ) (E:=Hop) (f:=fun z:ℂ=>z-q) (g:=fun z=>growOperator B z-growOperator B q-(z-q)•growDCLM q p B) (l:=𝓝 q) Z).mpr
  apply bounded_topology_tendsto
  have N:Tendsto (fun z:ℂ=>‖z-q‖) (𝓝 q) (𝓝 0):=by
    have C:Continuous (fun z:ℂ=>‖z-q‖):=(continuous_id.sub continuous_const).norm
    have E:=C.continuousAt (x:=q) |>.tendsto
    rw [sub_self,norm_zero] at E;exact E
  have A:=(N.const_mul (24/(q.re)^2*24*width B));simp only [mul_zero] at A
  apply squeeze_zero_norm' _ A
  filter_upwards [N.eventually (Iio_mem_nhds (show 0<q.re/2 by positivity))] with z hh
  rw [Real.norm_eq_abs,abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [norm_inv]
  by_cases w:z-q=0
  · rw [w];simp
  · have E:q+(z-q)=z:=by ring
    have G:=grow_op_taylor p hh.le B;rw [E] at G
    refine (mul_le_mul_of_nonneg_left G (inv_nonneg.mpr (norm_nonneg _))).trans ?_
    apply le_of_eq
    field_simp [norm_ne_zero_iff.mpr w,p.ne'] <;>ring
theorem grow_operator_holo (B:Band) {q:ℂ} (p:0<q.re):AnalyticAt ℂ (growOperator B) q:=by
  have O:IsOpen {q:ℂ|0<q.re}:=isOpen_lt continuous_const Complex.continuous_re
  have D:DifferentiableOn ℂ (growOperator B) {q:ℂ|0<q.re}:=fun z h=>(grow_operator_deriv h B).differentiableAt.differentiableWithinAt
  exact D.analyticAt (O.mem_nhds p)
#print axioms grow_operator_holo
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

