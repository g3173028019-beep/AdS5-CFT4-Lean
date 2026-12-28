import AdS5CFT4.Gauge.KKNonAbelianGeometry
/-! Arbitrary strictly positive scalar matrix and its genuine quadratic warp. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators
def positiveScalar(Ts:Mat):Prop:=∀v:Vec,v≠0→0<dot v (action Ts v)
def delta(Ts:Mat)(y:Vec):ℝ:=dot y (action Ts y)
theorem delta_pos(Ts:Mat)(hp:positiveScalar Ts)(y:Vec)(hy:unit y):0<delta Ts y:=by
  apply hp
  intro H
  rw [H] at hy
  simp [unit,dot] at hy

#print axioms delta_pos
end AdS5CFT4.Gauge.KKNonAbelian
