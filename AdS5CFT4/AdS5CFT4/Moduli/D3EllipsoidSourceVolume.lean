import AdS5CFT4.Moduli.D3EllipsoidSourceS3
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! Actual four-dimensional diagonal ellipsoid volume obtained
by determinant transport, not an anisotropic angular law assumed
in advance. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid.Source4
open Real Set Finset MeasureTheory Metric Matrix
open scoped ENNReal

def ellBall(b:A4):Set E4:={x | quad b x<1}
def rootProduct(b:A4):ℝ:=∏i:Fin 4,sqrt (b i)
theorem root_pos {b:A4}(bp:∀i,0<b i):0<rootProduct b:=by
  unfold rootProduct
  exact prod_pos fun i _=>sqrt_pos.2 (bp i)
theorem ellBall_meas(b:A4):MeasurableSet (ellBall b):=
  measurableSet_lt (quad_continuous b).measurable measurable_const
theorem volume_ball_relation:
    volume (ball (0:E4) 1)=ENNReal.ofReal (π^2/2):=by
  rw [InnerProductSpace.volume_ball_of_dim_even (show Module.finrank ℝ E4=2*2 by simp [E4])]
  norm_num [Nat.factorial]
  <;> ring

theorem ellipsoid_volume {b:A4}(bp:∀i,0<b i):
    volume (ellBall b)=ENNReal.ofReal (rootProduct b)⁻¹*ENNReal.ofReal (π^2/2):=by
  let T:Matrix (Fin 4) (Fin 4) ℝ:=Matrix.diagonal (fun i=>sqrt (b i))
  let e:=MeasurableEquiv.toLp 2 (Fin 4→ℝ)
  let B:Set (Fin 4→ℝ):=e ⁻¹' ball (0:E4) 1
  have bm:MeasurableSet B:=e.measurable measurableSet_ball
  have dt:T.det=rootProduct b:=by simp [T,rootProduct,Matrix.det_diagonal]
  have D:=Real.map_matrix_volume_pi_eq_smul_volume_pi (M:=T) (by rw [dt];exact (root_pos bp).ne')
  have V:=congrArg (fun μ:Measure (Fin 4→ℝ)=>μ B) D
  rw [Measure.map_apply T.mulVecLin.continuous_of_finiteDimensional.measurable bm,Measure.smul_apply,smul_eq_mul,dt,
    abs_of_pos (inv_pos.mpr (root_pos bp))] at V
  have U:T.mulVecLin ⁻¹' B=e ⁻¹' ellBall b:=by
    ext x
    simp only [B,Set.mem_preimage,Metric.mem_ball,dist_zero_right,ellBall,mem_setOf_eq]
    have S:‖e (T.mulVecLin x)‖^2=quad b (e x):=by
      rw [EuclideanSpace.norm_sq_eq,quad]
      apply sum_congr rfl;intro i _
      change ‖(T.mulVecLin x) i‖^2=b i*(x i)^2
      simp only [T,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal,Real.norm_eq_abs,sq_abs,mul_pow,sq_sqrt (bp i).le]
    rw [←S]
    constructor <;>intro h <;>nlinarith [norm_nonneg (e (T.mulVecLin x))]
  rw [U] at V
  have mp:MeasurePreserving e:=PiLp.volume_preserving_toLp (Fin 4)
  rw [mp.measure_preimage (ellBall_meas b).nullMeasurableSet] at V
  unfold B at V
  rw [mp.measure_preimage measurableSet_ball.nullMeasurableSet,volume_ball_relation] at V
  exact V

#print axioms ellipsoid_volume
end AdS5CFT4.Moduli.Ellipsoid.Source4
