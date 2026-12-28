import AdS5CFT4.Perturbative.ThermalScalarStrongLimit
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # Global AdS5 radial measure and the strong-coupling string readout

For the physical unit-radius Euclidean global AdS5 chart, determinant
of the time/radial block is one and the angular coordinate determinant
is r^6 times the unit S³ determinant. Thus the true s-wave radial
density is r³ and inverse radial coefficient 1+r², as used above.
S⁵ is held at its s-wave; its volume cancels in the Rayleigh quotient.
The leading effective winding mass and D3 string-length/coupling
dictionary l_s²=1/(4πg) (g²=λ/(16π²)) are the physical inputs.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalScalar
open Real Matrix MeasureTheory Set Filter
open scoped Matrix Topology

def globalMetric (r θ φ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  diagonal ![(1+r^2),(1+r^2)⁻¹,r^2,r^2*(sin θ)^2,r^2*(sin θ)^2*(sin φ)^2]

theorem actual_metric_det (r θ φ : ℝ) :
    (globalMetric r θ φ).det=r^6*(sin θ)^4*(sin φ)^2 := by
  unfold globalMetric
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]
  field_simp [show 1+r^2≠0 by positivity] <;>ring

theorem actual_measure {r θ φ : ℝ} (hr : 0≤r) :
    sqrt ((globalMetric r θ φ).det)=r^3*(sin θ)^2*|sin φ| := by
  rw [actual_metric_det]
  have E : r^6*(sin θ)^4*(sin φ)^2=(r^3*(sin θ)^2*|sin φ|)^2 := by rw [mul_pow,mul_pow,sq_abs];ring
  rw [E,sqrt_sq (by positivity)]

theorem actual_rr_inverse (r θ φ : ℝ) :
    ((globalMetric r θ φ) 1 1)⁻¹=1+r^2 := by
  simp [globalMetric,Matrix.diagonal_apply_eq]

theorem actual_radial_form (k : ℝ) (f : RadialCore) :
    rayleigh k f=(∫ r in Ioi (0:ℝ),
      r^3*((1+r^2)*(f.d r)^2+k^2*r^2*(f.val r)^2))/mass f := by
  have E (r : ℝ) : r^3*((1+r^2)*(f.d r)^2+k^2*r^2*(f.val r)^2)=
      derivDensity f.d r+momentDensity f.d r+k^2*momentDensity f.val r := by
    unfold derivDensity momentDensity
    ring
  have A : IntegrableOn (fun r=>derivDensity f.d r+momentDensity f.d r) (Ioi 0) :=
    f.kineticI.add f.curvedI
  have B : IntegrableOn (fun r=>k^2*momentDensity f.val r) (Ioi 0) := f.potentialI.const_mul _
  simp_rw [E]
  rw [integral_add A B,integral_add f.kineticI f.curvedI,integral_const_mul]
  rfl

def couplingTemperature (g : ℝ) := strongTemperature (sqrt (4*π*g))

theorem leading_dictionary {g : ℝ} (hg : 0≤g) :
    sqrt (4*π*g)/(2*π*c)=sqrt (g/(2*π)) := by
  have A : 0≤sqrt (4*π*g)/(2*π*c) := by positivity [c_pos]
  apply (sq_eq_sq₀ A (sqrt_nonneg _)).mp
  rw [div_pow,sq_sqrt (by positivity),mul_pow,mul_pow,c_sq,sq_sqrt (by positivity)]
  field_simp [pi_ne_zero] <;>ring

theorem actual_confined_strong_Hagedorn :
    Tendsto (fun g:ℝ=>couplingTemperature g-sqrt (g/(2*π))) atTop (𝓝 (1/(2*π))) := by
  have G : Tendsto (fun g:ℝ=>sqrt (4*π*g)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_const_mul_atTop_of_pos (by positivity : (0:ℝ)<4*π)).mpr tendsto_id)
  have H := actual_strong_temperature.comp G
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g hg
  change strongTemperature (sqrt (4*π*g))-sqrt (4*π*g)/(2*π*c)=_
  rw [leading_dictionary hg.le]
  rfl

#print axioms actual_metric_det
#print axioms actual_radial_form
#print axioms actual_confined_strong_Hagedorn
end AdS5CFT4.Perturbative.ThermalScalar
