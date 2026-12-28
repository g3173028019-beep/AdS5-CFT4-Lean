import AdS5CFT4.Gauge.KasnerDiagRadial
import AdS5CFT4.Gauge.KasnerDiagTime
import AdS5CFT4.Gauge.KasnerDiagSpatial
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
theorem actual_full_curvature(q ρ:ℝ)(Ps:Fin 3→ℝ)(a b c d:I):
    lowered q ρ Ps a b c d=diagCurv q ρ Ps a b c d:=by
  cases a with
  | none=>exact actual_curvature_radial q ρ Ps b c d
  | some a=>cases a with
    | none=>exact actual_curvature_time q ρ Ps b c d
    | some i=>exact actual_curvature_spatial q ρ Ps i b c d
#print axioms actual_full_curvature
end AdS5CFT4.Gauge.Kasner
