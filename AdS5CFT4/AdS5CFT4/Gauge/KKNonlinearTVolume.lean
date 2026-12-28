import AdS5CFT4.Gauge.KKNonlinearTMinor
import AdS5CFT4.Gauge.KKNonlinearTBlock
/-! The true scalar-warped twenty-prime metric determinant,
from the dimension-independent cofactor and actual tangent
frame. All determinant factors are checked on arbitrary
matrix blocks before inserting T and its minor. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators

def warpedBase(g:BMat)(Δ:ℝ):BMat:=sqrt Δ•g
def warpedFibre(Ts:Mat)(y:Vec)(V:T→Vec)(L:ℝ):Matrix T T ℝ:=
    (L^2/sqrt (delta Ts y))•tangentMinor Ts y V
def warpedAdapted(g:BMat)(Ts:Mat)(y:Vec)(V:T→Vec)(L:ℝ):TotalMat:=
    Matrix.fromBlocks (warpedBase g (delta Ts y)) 0 0 (warpedFibre Ts y V L)
def warpedCoordinate(g:BMat)(Ts:Mat)(y:Vec)(V:T→Vec)(L:ℝ)(C:Matrix T X ℝ):TotalMat:=
    (triangular C)ᵀ*warpedAdapted g Ts y V L*triangular C

theorem actual_warped_det(g:BMat)(Ts:Mat)(hT:Ts.det=1)(hp:positiveScalar Ts)(y:Vec)(hy:unit y)
    (V:T→Vec)(hf:(tangentMinor Ts y V).det=delta Ts y)(L:ℝ)(C:Matrix T X ℝ):
    (warpedCoordinate g Ts y V L C).det=L^10*delta Ts y*g.det:=
  actual_warped_block_det g (tangentMinor Ts y V) (delta_pos Ts hp y hy)
    hf L C

theorem actual_warped_volume(g:BMat)(Ts:Mat)(hT:Ts.det=1)(hp:positiveScalar Ts)(y:Vec)(hy:unit y)
    (V:T→Vec)(hf:(tangentMinor Ts y V).det=delta Ts y){L:ℝ}(hL:0<L)(C:Matrix T X ℝ):
    sqrt |(warpedCoordinate g Ts y V L C).det|=L^5*sqrt (delta Ts y)*sqrt |g.det|:=by
  rw [actual_warped_det g Ts hT hp y hy V hf]
  have D:=delta_pos Ts hp y hy
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hL.le _),abs_of_pos D,
    sqrt_mul (mul_nonneg (pow_nonneg hL.le _) D.le),sqrt_mul (pow_nonneg hL.le _),
    show L^10=(L^5)^2 by ring,sqrt_sq (pow_nonneg hL.le _)]
#print axioms actual_warped_volume
end AdS5CFT4.Gauge.KKNonAbelian
