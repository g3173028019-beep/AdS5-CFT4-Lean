import AdS5CFT4.Gauge.ShearComplexHorizonResolvent
import Mathlib.Analysis.Analytic.Constructions
/-! Analyticity of the fixed-band horizon scatter map and of its actual
resolvent. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open scoped Topology ContDiff Asymptotics
set_option backward.isDefEq.respectTransparency false in
theorem scatterOperator_holo {q:ℂ} (h:0<q.re) (B:Band):ContDiffAt ℂ ω (scatterOperator B) q:=by
  have bounded : IsBoundedSMul ℂ Hop :=
    IsBoundedSMul.of_norm_smul_le (fun z (A:Hop)=>ContinuousLinearMap.opNorm_smul_le z A)
  letI : IsBoundedSMul ℂ Hop := bounded
  have c:AnalyticAt ℂ (fun z:ℂ=>2*z) q:=analyticAt_const.mul analyticAt_id
  have a:AnalyticAt ℂ (fun z:ℂ=>(2*z)⁻¹) q:=c.inv (mul_ne_zero (by norm_num) (q_ne h))
  have b:AnalyticAt ℂ (fun z=>ampTailCLM B-growOperator B z) q:=analyticAt_const.sub (grow_operator_holo B h)
  exact (a.smul b).contDiffAt
theorem localMode_holo_fixed {q:ℂ} (h:0<q.re) (B:Band) (p:‖scatterOperator B q‖<1):
    ContDiffAt ℂ ω (localMode B) q:=by
  have u:IsUnit ((1:Hop)-scatterOperator B q):=(Units.oneSub (scatterOperator B q) p).isUnit
  have A:ContDiffAt ℂ ω (@Ring.inverse Hop _) (↑u.unit:Hop):=(analyticAt_inverse (A:=Hop) (𝕜:=ℂ) u.unit).contDiffAt
  rw [u.unit_spec] at A
  have V:=A.comp q (contDiffAt_const.sub (scatterOperator_holo h B))
  exact V.clm_apply contDiffAt_const
#print axioms localMode_holo_fixed
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
