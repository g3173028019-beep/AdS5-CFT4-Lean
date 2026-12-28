import AdS5CFT4.SUSY.PestunCartanSaddle
import AdS5CFT4.Localization.D5Wrapped
/-! Original smooth Cartan saddle action and absolute
Gaussian coefficient, Pestun 0712.2824v3 Eqs.2.33,
3.18--3.19. In the Wick contour Φ0=i a, Ki=i k_i,
the curvature and auxiliary terms are positive in the
chosen color metric. Actual normalized round sphere
volume reuses the independently integrated S⁴
hyperspherical metric determinant, with radius r
restored by its actual four-dimensional scaling.
This is a classical saddle identity, not a proof of
the full Q-exact deformation, measure, instantons or
one-loop cancellation. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.PestunLocal
open AdS5CFT4.Localization.D5Flux

def roundMetric(r A B C:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=r^2 • sphereFour A B C
theorem actual_round_density{r:ℝ}(R:0<r)(A B C:ℝ)(H:0≤jac A B C):
 Real.sqrt ((roundMetric r A B C).det)=r^4*jac A B C:=by
 rw [roundMetric,Matrix.det_smul,four_det]
 simp
 rw [show (r^2)^4*(jac A B C)^2=(r^4*jac A B C)^2 by ring,Real.sqrt_sq (by positivity)]
def roundVol(r:ℝ):ℝ:=r^4*fourArea
theorem actual_round_volume(r:ℝ):roundVol r=(8*π^2/3)*r^4:=by
 rw [roundVol,four_area];ring
def originalDensity(r a:ℝ)(k:Fin 7→ℝ):ℝ:=
 (2/r^2)*a^2+∑i:Fin 7,(k i)^2
theorem actual_saddle_density{r:ℝ}(R:0<r)(a:ℝ):
 originalDensity r a (targetK r a)=3*a^2/r^2:=by
 unfold originalDensity
 simp [targetK,div_pow];field_simp [R.ne'];ring
variable {N:ℕ}
def cartanNorm(a:Fin N→ℝ):ℝ:=∑i,a i^2
lemma actual_cartan_norm(a:Fin N→ℝ):
 Matrix.trace (Matrix.diagonal a*Matrix.diagonal a)=cartanNorm a:=by
 simp [Matrix.trace,cartanNorm,Matrix.diagonal_mul,Matrix.diag_apply,pow_two]
def originalSaddleAction(r g:ℝ)(a:Fin N→ℝ):ℝ:=
 roundVol r/g^2*∑i,originalDensity r (a i) (targetK r (a i))
theorem actual_gaussian_action(r g:ℝ)(R:0<r)(G:0<g)(a:Fin N→ℝ):
 originalSaddleAction r g a=(8*π^2*r^2/g^2)*cartanNorm a:=by
 unfold originalSaddleAction cartanNorm
 simp_rw [actual_saddle_density R]
 rw [actual_round_volume]
 have E:(∑i:Fin N,3*a i^2/r^2)=(3/r^2)*(∑i:Fin N,a i^2):=by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  ring
 rw [E];field_simp [R.ne',G.ne'] <;>ring
def matrixVariable(r:ℝ)(a:Fin N→ℝ):Fin N→ℝ:=fun i=>2*π*r*a i
theorem actual_matrix_model_scale(r g:ℝ)(R:0<r)(G:0<g)(a:Fin N→ℝ):
 originalSaddleAction r g a=(2/g^2)*cartanNorm (matrixVariable r a):=by
 rw [actual_gaussian_action r g R G]
 unfold cartanNorm matrixVariable
 rw [Finset.mul_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 ring
#print axioms actual_round_density
#print axioms actual_gaussian_action
#print axioms actual_matrix_model_scale
end AdS5CFT4.SUSY.PestunLocal
