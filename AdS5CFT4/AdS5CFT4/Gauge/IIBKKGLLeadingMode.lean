import AdS5CFT4.Gauge.IIBKKGLFirstHarmonic
import AdS5CFT4.Gauge.IIBKKTensorLichnerowicz
/-! The leading l=1 Gregory-Laflamme angular mode in its actual
north-pole graph chart. The threshold is the **operator** equation
with eigenvalue −5/L², not existence of a normalizable static
eigenfunction or a computed critical black-hole radius. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear.GL
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBProduct (I J M MM)

def northEvent (x:Coord I):Coord J
  | .inl i=>x i
  | .inr _=>0

theorem north_left(x:Coord I):leftCoord (northEvent x)=x:=rfl
theorem north_right(x:Coord I):rightCoord (northEvent x)=0:=rfl

theorem graph_det_nonsingular {L:ℝ}(lp:0<L):(graphMetric L 0).det≠0:=by
  rw [graph_metric_origin,Matrix.det_smul,Matrix.det_one,mul_one]
  exact pow_ne_zero _ (pow_ne_zero _ lp.ne')

theorem north_harmonic(H:Coord I→M)(x:Coord I){L:ℝ}(lp:0<L):
    angularLaplacian (graphMetric L 0) (fieldJet H graphY (northEvent x))=
      -(5/L^2)*(fieldJet H graphY (northEvent x)).Y:=by
  simp only [angularLaplacian,fieldJet,north_right,graphY_origin,mul_one]
  exact true_l1_angular_laplacian lp

theorem actual_first_KK_GL_operator {g:M}(hg:g.det≠0)
    (H:Coord I→M)(x:Coord I)(E:DDMat I){L:ℝ}(lp:0<L)
    (tt:TTJet g (fieldJet H graphY (northEvent x)))
    (tt2:TTSecond g (H x) E (metricSecond H x))
    (ein:∀i j,ricciJet g 0 E i j= -(4/L^2)*g i j):
    linearizedEinstein g (graphMetric L 0) E (metricSecond (graphMetric L) 0)
      (fieldJet H graphY (northEvent x)) L ↔
        ∀i j:I,shiftedLichnerowicz g (H x) E (metricSecond H x) i j= -(5/L^2)*H x i j:=by
  exact true_GL_threshold_equivalence hg (graph_det_nonsingular lp) E
    (metricSecond (graphMetric L) 0) (fieldJet H graphY (northEvent x)) tt tt2 L (5/L^2)
    ein (north_harmonic H x lp) (by simp [fieldJet,north_right,graphY_origin])

#print axioms actual_first_KK_GL_operator
end AdS5CFT4.Gauge.IIBLinear.GL
