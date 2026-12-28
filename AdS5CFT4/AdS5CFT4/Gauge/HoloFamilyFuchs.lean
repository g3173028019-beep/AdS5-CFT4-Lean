import AdS5CFT4.Gauge.HoloFamilyOperator
import AdS5CFT4.Gauge.UniformFuchsSolution
noncomputable section
namespace AdS5CFT4.Gauge.HoloFamily
open Set AdS5CFT4.Gauge.FuchsTaylor
variable {K V:Set ℂ}[CompactSpace K] {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
theorem holo_fuchs(VK:V⊆K)(hV:IsOpen V){A:ℝ→Holo K V (End E)}(HA:AnalyticAt ℝ A 0)(a:Holo K V E)
    (S:∀n≥1,∀q:K,IsUnit (FuchsTaylor.shift ((A 0).1 q) n))(Z:∀q:K,(A 0).1 q (a.1 q)=0):
    ∃y dy:ℝ→Holo K V E,AnalyticAt ℝ y 0∧y 0=a∧∃δ>0,∀t:ℝ,‖t‖<δ→HasDerivAt y (dy t) t∧t • dy t=holoOp (A t) (y t):=by
  letI : CompleteSpace (Holo K V E):=holo_complete VK hV
  have C:AnalyticAt ℝ (fun t=>holoOp (A t)) 0:=((holoOpCLM (K:=K) (V:=V) (E:=E)).restrictScalars ℝ).analyticAt _ |>.comp HA
  have T(n:ℕ)(hn:1≤n):IsUnit (FuchsTaylor.shift (holoOp (A 0)) n):=holo_op_shift_unit VK hV _ n (S n hn)
  have B:holoOp (A 0) a=0:=by apply Subtype.ext;apply ContinuousMap.ext;intro q;exact Z q
  obtain ⟨y,dy,F,Y0,δ,dp,J⟩:=AdS5CFT4.Gauge.BanachFuchs.actual_fuchs_analytic_solution C T a B
  exact ⟨y,dy,F,Y0,δ,dp,fun t ht=>by simpa only [zero_add] using J t ht⟩
end AdS5CFT4.Gauge.HoloFamily
