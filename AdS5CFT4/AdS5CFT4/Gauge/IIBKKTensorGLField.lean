import AdS5CFT4.Gauge.IIBKKTensorGLTrace
import AdS5CFT4.Gauge.IIBProductRicci
/-! The metric perturbation H(x)Y(y) is a genuine coordinate field.
Its original first/second partials realize exactly the separated
ModeJet used in the linearized Ricci rows. In product normal
coordinates at the event, the original 10d coordinate Ricci's
actual derivative in amplitude is modeRicci. Smoothness assumptions
are just regularity of those actual coordinate fields, not a
premise about their curvature or equations of motion. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear.GL
open Matrix Real Filter
open scoped Topology BigOperators
set_option maxRecDepth 2000
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBProduct (I J M MM block block_det)

def leftCoord(x:Coord J):Coord I:=fun i=>x (.inl i)
def rightCoord(x:Coord J):Coord I:=fun i=>x (.inr i)

theorem left_shift_left(x:Coord J)(a:I)(t:ℝ):leftCoord (shift x (.inl a) t)=shift (leftCoord x) a t:=by
  funext i;simp [leftCoord,shift]
theorem left_shift_right(x:Coord J)(a:I)(t:ℝ):leftCoord (shift x (.inr a) t)=leftCoord x:=by
  funext i;simp [leftCoord,shift]
theorem right_shift_left(x:Coord J)(a:I)(t:ℝ):rightCoord (shift x (.inl a) t)=rightCoord x:=by
  funext i;simp [rightCoord,shift]
theorem right_shift_right(x:Coord J)(a:I)(t:ℝ):rightCoord (shift x (.inr a) t)=shift (rightCoord x) a t:=by
  funext i;simp [rightCoord,shift]

def baseProduct(g s:Coord I→M)(x:Coord J):MM:=block (g (leftCoord x)) (s (rightCoord x))
def modeProduct(H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J):MM:=block (Y (rightCoord x)•H (leftCoord x)) 0

def scalarPart(Y:Coord I→ℝ)(y:Coord I)(a:I):ℝ:=deriv (fun t=>Y (shift y a t)) 0
def scalarSecond(Y:Coord I→ℝ)(y:Coord I)(a b:I):ℝ:=deriv (fun t=>scalarPart Y (shift y a t) b) 0
def SmoothScalar1(Y:Coord I→ℝ):Prop:=∀x a,DifferentiableAt ℝ (fun t=>Y (shift x a t)) 0
def SmoothScalar2(Y:Coord I→ℝ):Prop:=∀x a b,DifferentiableAt ℝ (fun t=>scalarPart Y (shift x a t) b) 0

def fieldJet(H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J):ModeJet where
  H:=H (leftCoord x)
  D:=metricPart H (leftCoord x)
  F:=metricSecond H (leftCoord x)
  Y:=Y (rightCoord x)
  DY:=scalarPart Y (rightCoord x)
  DDY:=scalarSecond Y (rightCoord x)

def basePart(g s:Coord I→M)(x:Coord J):DMat J
  | .inl a=>block (metricPart g (leftCoord x) a) 0
  | .inr a=>block 0 (metricPart s (rightCoord x) a)

def modePart(H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J):DMat J
  | .inl a=>block (Y (rightCoord x)•metricPart H (leftCoord x) a) 0
  | .inr a=>block (scalarPart Y (rightCoord x) a•H (leftCoord x)) 0

theorem actual_base_part(g s:Coord I→M)(x:Coord J)(a:J):
    metricPart (baseProduct g s) x a=basePart g s x a:=by
  ext i j
  cases a <;>cases i <;>cases j <;>
    simp [metricPart,baseProduct,basePart,block,left_shift_left,left_shift_right,
      right_shift_left,right_shift_right]

theorem actual_base_second(g s:Coord I→M)(x:Coord J)(a b:J):
    metricSecond (baseProduct g s) x a b=
      blockSecond (metricSecond g (leftCoord x)) (metricSecond s (rightCoord x)) a b:=by
  ext i j
  unfold metricSecond
  simp_rw [actual_base_part]
  cases a <;>cases b <;>cases i <;>cases j <;>
    simp [metricSecond,basePart,blockSecond,block,left_shift_left,left_shift_right,
      right_shift_left,right_shift_right]

theorem actual_mode_part {H:Coord I→M}{Y:Coord I→ℝ}(hH:Smooth1 H)(hY:SmoothScalar1 Y)
    (x:Coord J)(a:J):metricPart (modeProduct H Y) x a=modePart H Y x a:=by
  ext i j
  unfold metricPart modeProduct
  cases a <;>cases i <;>cases j <;>
    simp [modePart,block,left_shift_left,left_shift_right,right_shift_left,right_shift_right,
      Matrix.smul_apply,smul_eq_mul]
  all_goals exact Or.inl rfl

theorem actual_mode_second {H:Coord I→M}{Y:Coord I→ℝ}(hH:Smooth1 H)(hY:SmoothScalar1 Y)
    (hH2:Smooth2 H)(hY2:SmoothScalar2 Y)(x:Coord J)(a b:J):
    metricSecond (modeProduct H Y) x a b=secondPerturb (fieldJet H Y x) a b:=by
  ext i j
  unfold metricSecond
  simp_rw [actual_mode_part hH hY]
  cases a <;>cases b <;>cases i <;>cases j <;>
    simp [modePart,secondPerturb,fieldJet,block,left_shift_left,left_shift_right,
      right_shift_left,right_shift_right,Matrix.smul_apply,smul_eq_mul]
  all_goals exact Or.inl rfl

theorem actual_modeRicci(g s H:Coord I→M)(Y:Coord I→ℝ)(x:Coord J)
    (hg:(g (leftCoord x)).det≠0)(hs:(s (rightCoord x)).det≠0)
    (normalG:metricPart g (leftCoord x)=0)(normalS:metricPart s (rightCoord x)=0)
    (hH:Smooth1 H)(hY:SmoothScalar1 Y)(hH2:Smooth2 H)(hY2:SmoothScalar2 Y)
    (base1:Smooth1 (baseProduct g s))(base2:Smooth2 (baseProduct g s))
    (mode1:Smooth1 (modeProduct H Y))(mode2:Smooth2 (modeProduct H Y))(i j:J):
    HasDerivAt (fun t=>coordinateRicci (perturb (baseProduct g s) (modeProduct H Y) t) x i j)
      (modeRicci (g (leftCoord x)) (s (rightCoord x)) (metricSecond g (leftCoord x))
        (metricSecond s (rightCoord x)) (fieldJet H Y x) i j) 0:=by
  have N:metricPart (baseProduct g s) x=0:=by
    funext a
    rw [actual_base_part]
    cases a <;>simp [basePart,normalG,normalS,block] <;>ext i j <;>cases i <;>cases j <;>rfl
  have D:(baseProduct g s x).det≠0:=by
    unfold baseProduct
    rw [block_det]
    exact mul_ne_zero hg hs
  have T:=actual_normal_Ricci_linearization base1 mode1 base2 mode2 x D N i j
  have A:metricSecond (baseProduct g s) x=blockSecond (metricSecond g (leftCoord x)) (metricSecond s (rightCoord x)):=by
    funext a b;exact actual_base_second g s x a b
  have B:metricSecond (modeProduct H Y) x=secondPerturb (fieldJet H Y x):=by
    funext a b;exact actual_mode_second hH hY hH2 hY2 x a b
  rw [A,B] at T
  exact T

#print axioms actual_base_second
#print axioms actual_mode_part
#print axioms actual_mode_second
#print axioms actual_modeRicci
end AdS5CFT4.Gauge.IIBLinear.GL
