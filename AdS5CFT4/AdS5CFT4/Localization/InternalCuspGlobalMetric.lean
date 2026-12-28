import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Strong-coupling generalized cusp with zero spacetime angle and
nonzero internal S5 angle. Following 1105.5144 (B.1), signed radial
coordinate ρ crosses the AdS centre along a diameter. The endpoints
are antipodal in global boundary space (φ=0). Unit AdS2×S1 Lorentzian
metric and actual static string pullback; T=√λ/(2π) is external IIB
F1 normalization. -/
noncomputable section
open Real Matrix
open scoped Matrix
namespace AdS5CFT4.Localization.InternalCusp

def metric(ρ:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![-cosh ρ^2,0,0;0,1,0;0,0,1]
def frame(a:ℝ):Matrix (Fin 3) (Fin 2) ℝ:=!![1,0;0,1;0,a]
def worldMetric(ρ a:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=(frame a).transpose*metric ρ*frame a
def density(ρ a:ℝ):ℝ:=sqrt (-(worldMetric ρ a).det)

theorem pullback_actual(ρ a:ℝ):
    worldMetric ρ a=!![-cosh ρ^2,0;0,1+a^2]:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [worldMetric,frame,metric,Matrix.mul_apply,Fin.sum_univ_three,pow_two]

theorem density_eq(ρ a:ℝ):density ρ a=cosh ρ*sqrt (1+a^2):=by
  unfold density
  rw [pullback_actual,det_fin_two_of]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.empty_val',
    mul_zero,sub_zero,neg_mul,neg_neg]
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (cosh_pos ρ).le]

def momentum(ρ a:ℝ):ℝ:=cosh ρ*a/sqrt (1+a^2)
theorem density_derivative(ρ a:ℝ):HasDerivAt (density ρ) (momentum ρ a) a:=by
  have H:HasDerivAt (fun x:ℝ=>1+x^2) (2*a) a:=by
    convert (((hasDerivAt_id a).pow 2).const_add 1) using 1 <;> norm_num
  have H0:0 < 1+a^2:=by positivity
  have J:HasDerivAt (fun x:ℝ=>cosh ρ*sqrt (1+x^2)) (cosh ρ*(2*a/(2*sqrt (1+a^2)))) a:=by
    convert (H.sqrt H0.ne').const_mul (cosh ρ) using 1 <;> ring
  rw [show density ρ=fun x=>cosh ρ*sqrt (1+x^2) from funext (density_eq ρ)]
  apply J.congr_deriv
  unfold momentum
  field_simp [(sqrt_pos.2 H0).ne']

def rate(ℓ ρ:ℝ):ℝ:=ℓ/sqrt (cosh ρ^2-ℓ^2)
theorem rate_positive_den{ℓ:ℝ}(H:|ℓ| < 1)(ρ:ℝ):0 < cosh ρ^2-ℓ^2:=by
  have B:=pow_lt_pow_left₀ H (abs_nonneg ℓ) (by norm_num : 2≠0)
  rw [sq_abs] at B
  nlinarith [one_le_cosh ρ]

theorem rate_sqrt(ℓ ρ:ℝ)(H:|ℓ| < 1):
    sqrt (1+(rate ℓ ρ)^2)=cosh ρ/sqrt (cosh ρ^2-ℓ^2):=by
  have A:=rate_positive_den H ρ
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).1
  rw [sq_sqrt (by positivity),div_pow,sq_sqrt A.le,rate,div_pow,sq_sqrt A.le]
  field_simp [A.ne']
  <;>ring

theorem actual_conserved_momentum(ℓ ρ:ℝ)(H:|ℓ| < 1):momentum ρ (rate ℓ ρ)=ℓ:=by
  unfold momentum
  rw [rate_sqrt ℓ ρ H,rate]
  field_simp [(cosh_pos ρ).ne',(sqrt_pos.2 (rate_positive_den H ρ)).ne']
  <;>ring

def renorm(ρ a:ℝ):ℝ:=density ρ a-cosh ρ

theorem actual_point_calibration(ℓ ρ a:ℝ)(H:|ℓ| < 1):
    ℓ*a+sqrt (cosh ρ^2-ℓ^2)-cosh ρ≤ renorm ρ a:=by
  have A:=rate_positive_den H ρ
  have X:=sq_nonneg (sqrt (cosh ρ^2-ℓ^2)*a-ℓ)
  have J:=sq_sqrt A.le
  have R:0 ≤ cosh ρ*sqrt (1+a^2):=by positivity
  have E:(ℓ*a+sqrt (cosh ρ^2-ℓ^2))^2 ≤ (cosh ρ*sqrt (1+a^2))^2:=by
    rw [mul_pow,sq_sqrt (by positivity)]
    have T:(sqrt (cosh ρ^2-ℓ^2)*a)^2=(cosh ρ^2-ℓ^2)*a^2:=by rw [mul_pow,J]
    nlinarith only [X,J,T]
  have L:=le_of_sq_le_sq E R
  unfold renorm
  rw [density_eq]
  linarith only [L]

theorem equality_rate(ℓ ρ:ℝ)(H:|ℓ| < 1):
    renorm ρ (rate ℓ ρ)=ℓ*rate ℓ ρ+sqrt (cosh ρ^2-ℓ^2)-cosh ρ:=by
  unfold renorm
  rw [density_eq,rate_sqrt ℓ ρ H,rate]
  field_simp [(sqrt_pos.2 (rate_positive_den H ρ)).ne']
  rw [sq_sqrt (rate_positive_den H ρ).le]
  ring

#print axioms pullback_actual
#print axioms actual_conserved_momentum
#print axioms actual_point_calibration
#print axioms equality_rate
end AdS5CFT4.Localization.InternalCusp
