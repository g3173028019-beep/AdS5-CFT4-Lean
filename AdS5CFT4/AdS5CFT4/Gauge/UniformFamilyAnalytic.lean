import AdS5CFT4.Gauge.UniformFamilyPostcompose
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
/-! Generic Banach-space analytic applicability and actual
point evaluation. Use the normed continuous-map instances
before specializing to a concrete compact interval. -/
noncomputable section
namespace AdS5CFT4.Gauge.UniformRadial
open AdS5CFT4.Gauge.FuchsTaylor
variable {K E:Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
theorem family_op_analytic{A:ℝ→C(K,End E)}{t:ℝ}(H:AnalyticAt ℝ A t):
    AnalyticAt ℝ (fun x=>familyOp (A x)) t:=by
  let F:=(familyOpCLM (K:=K) (E:=E)).restrictScalars ℝ
  change AnalyticAt ℝ (F ∘ A) t
  exact (F.analyticAt _).comp H
theorem family_op_continuous{A:ℝ→C(K,End E)}(H:Continuous A):
    Continuous (fun t=>familyOp (A t)):=(familyOpCLM (K:=K) (E:=E)).continuous.comp H
def familyEvalLin(q:K):C(K,E)→ₗ[ℝ]E where
  toFun := fun f=>f q
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def familyEvalCLM(q:K):= (familyEvalLin (E:=E) q).mkContinuous 1
  (fun f:C(K,E)=>by rw [one_mul];exact ContinuousMap.norm_coe_le_norm f q)
theorem family_eval_analytic{y:ℝ→C(K,E)}{t:ℝ}(H:AnalyticAt ℝ y t)(q:K):
    AnalyticAt ℝ (fun x=>y x q) t:=
  (familyEvalCLM (E:=E) q).analyticAt _ |>.comp H
theorem family_eval_derivative{y:ℝ→C(K,E)}{dy:C(K,E)}{t:ℝ}
    (H:HasDerivAt y dy t)(q:K):HasDerivAt (fun x=>y x q) (dy q) t:=
  (familyEvalCLM (E:=E) q).hasFDerivAt.comp_hasDerivAt t H
#print axioms family_eval_derivative
end AdS5CFT4.Gauge.UniformRadial
