import AdS5CFT4.Gauge.TensorMomentumJostOperator
import AdS5CFT4.Gauge.ShearComplexMatchAnalytic
/-! Fixed-band nonzero-k horizon analyticity. The physically derived
weight ratio is a constant bounded multiplication operator when k and
the radial band are fixed. Thus the genuinely analytic optical kernel
is preserved, rather than differentiating an adaptively chosen chart. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.Chaos.Euler (mulOp)
open scoped Topology ContDiff
theorem tensorScatter_holo {q:ℂ} (h:0<q.re) (k:ℝ) (B:Band):
    ContDiffAt ℂ ω (tensorScatter k B) q:=
  (scatterOperator_holo h B).clm_comp contDiffAt_const
def fixedTensorMode (k:ℝ) (B:Band) (q:ℂ):S:=
  Ring.inverse (1-tensorScatter k B q) (ContinuousMap.const _ 1)
theorem fixedTensorMode_eq (k:ℝ) {q:ℂ} (h:0<q.re):
    fixedTensorMode k (narrowK k q h) q=tensorMode k q h:=rfl
theorem fixedTensorMode_holo {q:ℂ} (h:0<q.re) (k:ℝ) (B:Band) (p:‖tensorScatter k B q‖<1):
    ContDiffAt ℂ ω (fixedTensorMode k B) q:=by
  have u:IsUnit ((1:Hop)-tensorScatter k B q):=(Units.oneSub (tensorScatter k B q) p).isUnit
  have A:ContDiffAt ℂ ω (@Ring.inverse Hop _) (↑u.unit:Hop):=
    (analyticAt_inverse (A:=Hop) (𝕜:=ℂ) u.unit).contDiffAt
  rw [u.unit_spec] at A
  exact (A.comp q (contDiffAt_const.sub (tensorScatter_holo h k B))).clm_apply contDiffAt_const
theorem fixed_kMode_law {q:ℂ} (h:0<q.re) (k:ℝ) (B:Band) (p:‖tensorScatter k B q‖<1) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    extn (fixedTensorMode k B q) t=1+scatterC q B (weightMap k B*fixedTensorMode k B q) t:=by
  let T:=tensorScatter k B q
  have H:((1-T)*Ring.inverse (1-T):Hop)=1:=by rw [NormedRing.inverse_one_sub T p];exact (Units.oneSub T p).mul_inv
  have E:=congrArg (fun Z:Hop=>Z (ContinuousMap.const _ 1)) H
  have A:fixedTensorMode k B q-T (fixedTensorMode k B q)=ContinuousMap.const _ 1:=E
  have K:fixedTensorMode k B q=ContinuousMap.const _ 1+T (fixedTensorMode k B q):=sub_eq_iff_eq_add.mp A
  let x:Seg:=⟨t,ht⟩
  have v:=congrArg (fun f:S=>f x) K
  rw [show extn (fixedTensorMode k B q) t=fixedTensorMode k B q x from ext_val _ x]
  change _=1+scatterMapC q h B (weightMap k B*fixedTensorMode k B q) x
  rw [←scatterOperator_map h];exact v
theorem fixed_kMode_nearby (k:ℝ) {q:ℂ} (h:0<q.re):
    ∀ᶠ z in 𝓝 q,∃p:0<z.re,‖tensorScatter k (narrowK k q h) z‖<1:=by
  have b:∀ᶠ z in 𝓝 q,q.re/2<z.re:=Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [b] with z a
  have p:0<z.re:=by linarith
  have f:0<1+k^2/3:=by positivity
  have W:=narrow_bound (div_pos h f)
  have A:width (narrowK k q h)*(1+k^2/3)≤q.re/100:=by
    have E:=mul_le_mul_of_nonneg_right W f.le
    have v:q.re/(1+k^2/3)/100*(1+k^2/3)=q.re/100:=by field_simp [f.ne'] <;>ring
    rw [v] at E;exact E
  have zr:0<‖z‖:=norm_pos_iff.mpr (q_ne p)
  refine ⟨p,(tensor_scatter_bound p k _).trans_lt ?_⟩
  calc _=24*(width (narrowK k q h)*(1+k^2/3))/‖z‖:=by ring
    _<1:=(div_lt_one zr).mpr (by linarith [re_norm p])
#print axioms fixedTensorMode_holo
#print axioms fixed_kMode_nearby
end AdS5CFT4.Gauge.TensorMomentum
