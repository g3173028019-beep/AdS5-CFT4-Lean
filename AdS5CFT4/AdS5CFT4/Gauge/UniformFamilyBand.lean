import AdS5CFT4.Gauge.UniformFamilyAnalytic
import AdS5CFT4.Gauge.CompactLinearBand
/-! Compact-band Dyson evolution on continuous parameter
families, using the same original norm/convergence proof.
Only strictly positive radii, with no singular division. -/
noncomputable section
namespace AdS5CFT4.Gauge.UniformRadial
open Real Set AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.CompactLinear
variable {K E:Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
theorem actual_family_band{A:ℝ→C(K,FuchsTaylor.End E)}{l r0 u:ℝ}(lp:0<l)
    (H:ContinuousOn A (Icc l u))(R:r0∈Ioo l u)(a:C(K,E)):
    ∃y:ℝ→C(K,E),y r0=a∧∀r∈Ioo l u,HasDerivAt y ((r⁻¹:ℝ) • familyOp (A r) (y r)) r:=by
  let C:=fun r=>familyOp (A r)
  let B:ℝ→C(K,E)→L[ℝ]C(K,E):=fun r=>r⁻¹ • (C r).restrictScalars ℝ
  have CC:ContinuousOn C (Icc l u):=(familyOpCLM (K:=K) (E:=E)).continuous.comp_continuousOn H
  have D:ContinuousOn (fun r=>(C r).restrictScalars ℝ) (Icc l u):=
    (ContinuousLinearMap.continuous_restrictScalars ℝ).comp_continuousOn CC
  have V:ContinuousOn (fun r:ℝ=>r⁻¹) (Icc l u):=continuousOn_id.inv₀ (fun r hr=>(lp.trans_le hr.1).ne')
  have HB:ContinuousOn B (Icc l u):=V.smul D
  obtain ⟨y,Y,J⟩:=compact_linear_exists HB R a
  exact ⟨y,Y,J⟩
#print axioms actual_family_band
end AdS5CFT4.Gauge.UniformRadial
