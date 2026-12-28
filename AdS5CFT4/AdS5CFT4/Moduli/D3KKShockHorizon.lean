import AdS5CFT4.Moduli.D3KKShockJunction
import AdS5CFT4.Gauge.ChaosShockFront
import AdS5CFT4.Gauge.IIBKKGLFirstHarmonic
/-! Original dimensionless horizon chart of the ten-dimensional
black D3 × S5 throat, after the common metric factor L² is removed.
Reusing the checked exterior Kruskal coefficient and measured
Cartesian round S5 graph chart rather than inserting extra
flat dimensions by analogy. At an internal normal point
only the 3 exterior spatial directions have UV derivative.
The exact null shape jump therefore contains BOTH transverse
Hessian traces but the mass term still counts only 3 warped
directions. Standard null-shell stress junction is a physical input. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKShock
open Ix
open Filter Set Real Matrix
open scoped BigOperators
open AdS5CFT4.Gauge.Chaos (nullCoef warp horizon_data)
open AdS5CFT4.Gauge.IIBLinear (shift metricPart)
open AdS5CFT4.Gauge.IIBLinear.GL (graphMetric graph_metric_origin graph_metric_normal)
abbrev Screen:=Fin 3⊕Fin 5

def weights(t:ℝ):Screen→ℝ
  | .inl _=>warp t
  | .inr _=>1
def weightsD:Screen→ℝ
  | .inl _=>-2
  | .inr _=>0

theorem actual_weight(j:Screen):HasDerivAt (fun t=>weights t j) (weightsD j) 0:=by
  cases j with
  | inl i=>exact horizon_data.2.2.1
  | inr i=>exact hasDerivAt_const _ _
theorem at_zero(j:Screen):weights 0 j=1:=by cases j <;>simp [weights,horizon_data.2.1]

/-- Actual product metric in the genuine sphere normal graph patch.
The sole nontrivial extra coordinate dependence is the internal
graphMetric block, obtained from pullback of the Euclidean S5 sphere. -/
def metric(z:ℝ)(s:Fin 5→ℝ):Ix Screen→Ix Screen→ℝ
  | y (.inr i),y (.inr j)=>graphMetric 1 s i j
  | a,b=>cov (nullCoef z) (weights z) a b

theorem actual_metric_at_normal(z:ℝ)(i j:Ix Screen):
    metric z 0 i j=cov (nullCoef z) (weights z) i j:=by
  cases i <;>cases j <;>try rfl
  case y.u i => cases i <;> rfl
  case y.v i => cases i <;> rfl
  case y.y i j =>
    cases i <;>cases j <;>try rfl
    rw [metric,graph_metric_origin]
    simp [cov,weights,Matrix.smul_apply,Matrix.one_apply]

def angularShift(i:Ix Screen)(t:ℝ):Fin 5→ℝ:=
  match i with
  | y (.inr a)=>shift 0 a t
  | _=>0

theorem metric_jet_actual(V:ℝ)(i j k:Ix Screen):
    deriv (fun t:ℝ=>metric ((if i=u then t else 0)*(V+(if i=v then t else 0))) (angularShift i t) j k) 0=
      dCov (deriv nullCoef 0) weightsD V i j k:=by
  have E:=(actual_cov_jet (J:=Screen) horizon_data.2.2.2.hasDerivAt actual_weight V i j k).deriv
  cases j <;>cases k <;>try simpa only [metric] using E
  case y.y a b =>
    cases a <;>cases b <;>try simpa only [metric] using E
    case inr.inr a b =>
      cases i <;>try simp [metric,angularShift,dCov,cov,weightsD]
      case y c =>
        cases c <;>try simp [metric,angularShift,dCov,cov,weightsD]
        case inr c =>
          have H:=congrFun (congrFun (congrFun (graph_metric_normal 1) c) a) b
          simpa [metric,angularShift,metricPart,dCov] using H

def actualJump(V h:ℝ)(g:Screen→ℝ)(D:Screen→Screen→ℝ):ℝ:=
  expansion (nullCoef 0) (weights 0) (deriv nullCoef 0) weightsD (V+h) g D-
  expansion (nullCoef 0) (weights 0) (deriv nullCoef 0) weightsD V 0 0

theorem geometric_horizon_jump(V h:ℝ)(g:Screen→ℝ)(D:Screen→Screen→ℝ):
    actualJump V h g D=(∑i:Fin 3,D (.inl i) (.inl i))+(∑i:Fin 5,D (.inr i) (.inr i))-6*h:=by
  unfold actualJump
  rw [actual_jump,horizon_data.1]
  simp_rw [at_zero,div_one,Fintype.sum_sum_type,weightsD]
  norm_num [Finset.sum_const]
  <;>ring

/-- The chart really is the measured round S5 at the event:
the inverse internal Gram is δ and its first derivatives vanish. -/
theorem round_normal_at_event:
    graphMetric 1 0=(1:Matrix (Fin 5) (Fin 5) ℝ) ∧ metricPart (graphMetric 1) 0=0:=by
  refine ⟨?_,graph_metric_normal 1⟩
  rw [graph_metric_origin]
  simp

#print axioms actual_metric_at_normal
#print axioms metric_jet_actual
#print axioms geometric_horizon_jump
end AdS5CFT4.Moduli.KKShock
