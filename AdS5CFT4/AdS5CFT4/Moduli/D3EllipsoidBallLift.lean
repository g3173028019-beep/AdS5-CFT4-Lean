import AdS5CFT4.Moduli.D3EllipsoidBallUVArea
import AdS5CFT4.Moduli.TenRTWarpedArea
/-! Bind the selected hemisphere trial to the original ten-dimensional
D3 metric, rather than assuming an unwarped product sphere. Actual
unit S⁵ tangent frames give the measured inverse scalar-matrix block
and exact determinant cancellation. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Matrix Finset MeasureTheory Set
open scoped BigOperators Matrix Interval
open TenRT.Warped (column pair fiber liftGram actual_frame actual_lift5)

private theorem diag_pair {n:ℕ}(d u v:Fin (n+1)→ℝ):
    pair (diagonal d) u v=∑i,u i*d i*v i:=by
  simp [pair,Matrix.diagonal_apply,mul_ite,ite_mul]

def actualT (a:R6)(r:ℝ):Matrix (Fin 6) (Fin 6) ℝ:=diagonal (eig a r)

theorem ellipsoid_T_det {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r):(actualT a r).det=1:=by
  rw [actualT,Matrix.det_diagonal,prod_eig an rp]

theorem frame_unit (O:Matrix (Fin 6) (Fin 6) ℝ)(hO:Oᵀ*O=1):Unit (column O 0):=by
  have H:=actual_frame O hO 0 0
  simpa [Unit,pow_two] using H

theorem frame_tangent (O:Matrix (Fin 6) (Fin 6) ℝ)(hO:Oᵀ*O=1)(j:Fin 5):
    Tangent (column O 0) (column O j.succ):=by
  have H:=actual_frame O hO 0 j.succ
  simpa [Tangent,Ne.symm (Fin.succ_ne_zero j)] using H

theorem frame_actual_delta (a:R6)(r:ℝ)(O:Matrix (Fin 6) (Fin 6) ℝ):
    TenRT.Warped.delta (actualT a r) O=delta a r (column O 0):=by
  rw [TenRT.Warped.actual_delta,actualT,diag_pair]
  unfold delta
  apply sum_congr rfl
  intro i _
  ring

theorem frame_actual_fiber (a:R6)(r:ℝ)(O:Matrix (Fin 6) (Fin 6) ℝ)(i j:Fin 5):
    fiber (actualT a r) O i j=∑k:Fin 6,(eig a r k)⁻¹*column O i.succ k*column O j.succ k:=by
  rw [TenRT.Warped.actual_fiber,actualT,Matrix.inv_diagonal,diag_pair]
  apply sum_congr rfl
  intro k _
  simp
  ring

def worldAngular (O:Matrix (Fin 6) (Fin 6) ℝ):Fin 3⊕Fin 5→R6
  | .inl _=>0
  | .inr j=>column O j.succ

def worldParallel (ρ d:ℝ):Fin 3⊕Fin 5→FourTangent
  | .inl i=>hemiTangents ρ d i
  | .inr _=>0

def worldRadial (L:ℝ)(a:R6)(z:ℝ):Fin 3⊕Fin 5→ℝ
  | .inl i=>if i=0 then deriv (areaRadius L a) z else 0
  | .inr _=>0

def worldActualGram (L:ℝ)(a:R6)(z ρ d:ℝ)(O:Matrix (Fin 6) (Fin 6) ℝ):
    Matrix (Fin 3⊕Fin 5) (Fin 3⊕Fin 5) ℝ:=
  Matrix.of (fun i j=>actualD3Metric L a (areaRadius L a z) (column O 0)
    (worldAngular O i) (worldAngular O j) (worldParallel ρ d i) (worldParallel ρ d j)
    (worldRadial L a z i) (worldRadial L a z j))

theorem world_actual_warped {L z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (zp:0<z)(ρ d:ℝ)(O:Matrix (Fin 6) (Fin 6) ℝ)(hO:Oᵀ*O=1):
    worldActualGram L a z ρ d O=
      liftGram (actualAreaGram L a z ρ d) (fiber (actualT a (areaRadius L a z)) O)
        (TenRT.Warped.delta (actualT a (areaRadius L a z)) O) L:=by
  let r:=areaRadius L a z
  have rp:0<r:=(areaRadius_spec Lp an az zp).1
  have U:=frame_unit O hO
  have tan(i:Fin 3⊕Fin 5):Tangent (column O 0) (worldAngular O i):=by
    cases i with
    | inl j=>simp [Tangent,worldAngular]
    | inr j=>exact frame_tangent O hO j
  ext i j
  rw [worldActualGram,Matrix.of_apply,actual_metric_pullback Lp an rp U _ _ _ _ _ _ (tan i) (tan j)]
  change uplift L a r _ _ _ _ _ _ _=_
  rw [frame_actual_delta]
  cases i <;>cases j
  all_goals simp only [uplift,worldAngular,worldRadial,worldParallel,Pi.zero_apply,
    liftGram,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul]
  · simp [actualAreaGram]
  · simp [metric5,minkowski4]
  · simp [metric5,minkowski4]
  · rw [frame_actual_fiber]
    simp [metric5,minkowski4]

theorem actual_warped_ball_density {L R z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (zp:0<z)(lt:z<R)(O:Matrix (Fin 6) (Fin 6) ℝ)(hO:Oᵀ*O=1):
    sqrt (worldActualGram L a z (hemiRho R z) (deriv (hemiRho R) z) O).det=
      L^5*(L^3*warpBallDensity L R a z):=by
  have rp:=(areaRadius_spec Lp an az zp).1
  have D:0<TenRT.Warped.delta (actualT a (areaRadius L a z)) O:=by
    rw [frame_actual_delta]
    exact delta_pos an rp (frame_unit O hO)
  rw [world_actual_warped Lp an az zp _ _ O hO,
    actual_lift5 _ _ O Lp D (ellipsoid_T_det an rp) hO,
    actual_hemisphere_density Lp an az zp lt]

#print axioms frame_actual_delta
#print axioms frame_actual_fiber
#print axioms world_actual_warped
#print axioms actual_warped_ball_density
end AdS5CFT4.Moduli.Ellipsoid
