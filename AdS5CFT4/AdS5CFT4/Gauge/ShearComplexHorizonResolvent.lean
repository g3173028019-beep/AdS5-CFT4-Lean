import AdS5CFT4.Gauge.ShearComplexHorizonOperator
import Mathlib.Analysis.Analytic.Inverse
/-! Local Banach-holomorphic actual horizon Jost family. Fix the radial
band at q₀; the uniform operator derivative proved using the true
unbounded optical separations gives a local holomorphic inverse of
1−T(q). This avoids claiming holomorphy of an adaptively varying band. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open scoped Topology ContDiff
def ampTailMap (B:Band) (U:S):S:=
  ⟨fun t=>tail (amp B U) t,continuousOn_iff_continuous_restrict.mp (tail_cont (amp_cont B U).measurable (amp_bound B U))⟩
def ampTailLinear (B:Band):S→ₗ[ℂ] S where
  toFun U:=ampTailMap B U
  map_add' U V:=by
    ext t;change tail (amp B (U+V)) t=tail (amp B U) t+tail (amp B V) t
    unfold tail;simp_rw [amp_add]
    exact intervalIntegral.integral_add ((amp_cont B U).intervalIntegrable ..) ((amp_cont B V).intervalIntegrable ..)
  map_smul' c U:=by
    ext t;change tail (amp B (c•U)) t=c*tail (amp B U) t
    unfold tail;simp_rw [amp_smul,intervalIntegral.integral_const_mul]
def ampTailCLM (B:Band):Hop:=(ampTailLinear B).mkContinuous (24*width B) (fun U=>by
  apply (ContinuousMap.norm_le _ (cap_nonneg B U)).mpr;intro t
  exact (tail_bound t.property.2 (amp_bound B U)).trans (mul_le_of_le_one_right (cap_nonneg B U) (by linarith [t.property.1])))
def scatterOperator (B:Band) (q:ℂ):Hop:=(2*q)⁻¹•(ampTailCLM B-growOperator B q)
theorem scatterOperator_map {q:ℂ} (h:0<q.re) (B:Band) (U:S):
    scatterOperator B q U=scatterMapC q h B U:=by
  unfold scatterOperator growOperator;rw [dif_pos h]
  ext t;change (2*q)⁻¹*(tail (amp B U) t-growTailC q B U t)=scatterC q B U t
  unfold scatterC;ring
theorem scatterOperator_bound {q:ℂ} (h:0<q.re) (B:Band):‖scatterOperator B q‖≤24*width B/‖q‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [(width_pos B).le])
  intro U;rw [scatterOperator_map h]
  refine (scatterC_norm h B U).trans ?_
  unfold cap;ring_nf;exact le_rfl
def localMode (B:Band) (q:ℂ):S:=Ring.inverse (1-scatterOperator B q) (ContinuousMap.const _ 1)
theorem localMode_law (B:Band) {q:ℂ} (h:0<q.re) (p:‖scatterOperator B q‖<1) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    extn (localMode B q) t=1+scatterC q B (localMode B q) t:=by
  let T:=scatterOperator B q
  have H:((1-T)*Ring.inverse (1-T):Hop)=1:=by rw [NormedRing.inverse_one_sub T p];exact (Units.oneSub T p).mul_inv
  have E:=congrArg (fun Z:Hop=>Z (ContinuousMap.const _ 1)) H
  have A:localMode B q-T (localMode B q)=ContinuousMap.const _ 1:=E
  have K:localMode B q=ContinuousMap.const _ 1+T (localMode B q):=sub_eq_iff_eq_add.mp A
  let x:Seg:=⟨t,ht⟩
  have v:=congrArg (fun f:S=>f x) K
  rw [show extn (localMode B q) t=localMode B q x from ext_val _ x]
  change _=1+scatterMapC q h B (localMode B q) x
  rw [←scatterOperator_map h];exact v
#print axioms scatterOperator_bound
#print axioms localMode_law
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
