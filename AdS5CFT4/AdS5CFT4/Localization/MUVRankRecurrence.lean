import AdS5CFT4.Localization.MUVRankCells
/-! # Complete convergent lattice rank recurrences, N=2,3
The actual weight-zero Casimir is represented by down₁ raise₀.
Every sum is absolutely convergent, actual derivative exchanges
were independently proved, and the zero lattice vector is included.
No all-rank Jacobi recurrence or full physical localization identity
is inferred from these two complete finite-rank tests.
-/
noncomputable section
open Complex Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate
namespace AdS5CFT4.Localization.MUV
open IIBR4Lattice DGWLattice DGWRankLattice DGWRankPolynomial

def casimir(F:ℝ→ℝ→ℂ):ℝ→ℝ→ℂ:=down 1 (raise 0 F)
theorem true_rank23(x y:ℝ)(Y:0 < y):
    casimir (Wxy 2 0) x y=2*Wxy 3 0 x y-6*Wxy 2 0 x y:=by
  rw [casimir,down_weight_one (by decide) x y Y,true_sum_down (by decide) x y Y]
  simp_rw [local_rank23 _ x y Y]
  have A:Summable (fun v:Lattice↦radialXY 3 0 v x y):=(xy_abs (by decide) 0 x y Y).of_norm
  have B:Summable (fun v:Lattice↦radialXY 2 0 v x y):=(xy_abs (by decide) 0 x y Y).of_norm
  rw [Summable.tsum_sub (A.mul_left (2:ℂ)) (B.mul_left (6:ℂ)),tsum_mul_left,tsum_mul_left]
  unfold Wxy;ring

theorem true_rank34(x y:ℝ)(Y:0 < y):
    casimir (Wxy 3 0) x y=6*Wxy 4 0 x y-16*Wxy 3 0 x y+12*Wxy 2 0 x y:=by
  rw [casimir,down_weight_one (by decide) x y Y,true_sum_down (by decide) x y Y]
  simp_rw [local_rank34 _ x y Y]
  have A:Summable (fun v:Lattice↦radialXY 4 0 v x y):=(xy_abs (by decide) 0 x y Y).of_norm
  have B:Summable (fun v:Lattice↦radialXY 3 0 v x y):=(xy_abs (by decide) 0 x y Y).of_norm
  have C:Summable (fun v:Lattice↦radialXY 2 0 v x y):=(xy_abs (by decide) 0 x y Y).of_norm
  rw [Summable.tsum_add ((A.mul_left (6:ℂ)).sub (B.mul_left (16:ℂ))) (C.mul_left (12:ℂ)),
    Summable.tsum_sub (A.mul_left (6:ℂ)) (B.mul_left (16:ℂ)),tsum_mul_left,tsum_mul_left,tsum_mul_left]
  unfold Wxy;ring
#print axioms true_rank23
#print axioms true_rank34
end AdS5CFT4.Localization.MUV
