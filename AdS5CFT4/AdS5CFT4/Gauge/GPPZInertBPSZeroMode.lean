import AdS5CFT4.Gauge.GPPZInertBPSFamily
import AdS5CFT4.Gauge.GPPZInertNormLimit
/-! Actual zero-mass normalizable σ mode as the tangent to the
physically specified GPPZ condensate BPS family. No appeal to
a formal moduli count: both the mode and the literal family
derivatives were independently constructed. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZInert
open AdS5CFT4.Moduli.RGWall.GPPZ

theorem actual_zero_tangent (L u:ℝ):
    HasDerivAt (fun c=>etaBG L c u) (2*η 0 L u) 0 ∧
    HasDerivAt (fun c=>warpBG L c u) 0 0 ∧
    HasDerivAt (fun _:ℝ=>phi L u) 0 0 ∧ mass2 0 L=0:=by
  have E:=parameter_tangent L u
  obtain ⟨A,B⟩:=zero_mode L u
  rw [B]
  exact ⟨E.1,E.2.1,E.2.2,A⟩
#print axioms actual_zero_tangent
end AdS5CFT4.Gauge.GPPZInert
