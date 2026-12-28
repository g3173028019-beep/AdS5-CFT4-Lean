import AdS5CFT4.Perturbative.O6SigmaHessian
import AdS5CFT4.Moduli.D3ProductRicci

/-! Independent geometric check: reuse the actual differentiated
signed-quadric connection of the D3 S⁵. Identify its genuine
normal curvature term at the north point with the transverse
quadratic term already obtained by the direct fluctuation
embedding. Also read out the projected Ricci contraction in
the physical five-dimensional tangent space (not six). -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Sigma
open Real Finset
open AdS5CFT4.Moduli.IIB

def north:V 6:=fun i=>if i=0 then 1 else 0
def tangentLift(y:V5):V 6:=Fin.cases 0 y
def circleSpeed(k:ℝ):V5:=fun i=>if i=0 then k else 0

theorem lift_dot(y v:V5):
    g sphereSign (tangentLift y) (tangentLift v)=dot5 y v:=by
  simp [g,sphereSign,tangentLift,dot5,Fin.sum_univ_succ]

theorem north_unit:g sphereSign north north=1:=by
  simp [g,north,sphereSign]

theorem north_normal(y:V5):g sphereSign north (tangentLift y)=0:=by
  simp [g,north,sphereSign,tangentLift]

theorem circle_tangent_squared(k:ℝ):dot5 (circleSpeed k) (circleSpeed k)=k^2:=by
  unfold dot5 circleSpeed
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [pow_two]

theorem circle_tangent_inner(y:V5)(k:ℝ):dot5 y (circleSpeed k)=y 0*k:=by
  simp [dot5,circleSpeed,mul_ite]

theorem tangent_dot_norm(y:V5):dot5 y y=norm5 y:=by
  simp [dot5,norm5,pow_two]

theorem actual_shape_hessian(y:V5)(k:ℝ):
    g sphereSign (shapeR sphereSign 1 (tangentLift y)
      (tangentLift (circleSpeed k)) (tangentLift (circleSpeed k))) (tangentLift y)
      =k^2*transverse4 y:=by
  rw [shapeR,g_sub_l,g_smul_l,g_smul_l,div_one,div_one,lift_dot,lift_dot,lift_dot,lift_dot,
    circle_tangent_squared,circle_tangent_inner,tangent_dot_norm,norm_split]
  have H:dot5 (circleSpeed k) y=y 0*k:=by
    rw [dot5,show ∑i:Fin 5,circleSpeed k i*y i=∑i:Fin 5,y i*circleSpeed k i by
      apply Finset.sum_congr rfl;intro i _;ring]
    exact circle_tangent_inner y k
  rw [H]
  ring

theorem actual_tangent_Ricci(y v:V5):
    quadricRicci sphereSign 1 north (tangentLift y) (tangentLift v)=4*dot5 y v:=by
  rw [gauss_trace sphereSign one_ne_zero (by simp [sphereSign]) north_unit
    (north_normal y) (north_normal v),lift_dot]
  norm_num

#print axioms actual_shape_hessian
#print axioms actual_tangent_Ricci
end AdS5CFT4.Perturbative.O6Sigma
