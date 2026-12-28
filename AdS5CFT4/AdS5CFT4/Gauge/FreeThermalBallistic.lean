import AdS5CFT4.Gauge.FreeThermalVarianceMoment
import AdS5CFT4.Gauge.FreeThermalContinuum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.Mul
/-! Actual number-diagonal zero-spatial-momentum shear susceptibility
of the free thermal gas. The stress weight per massless mode is
p_x p_y/E. The angular factor is the true S² average, and the radial
weight is the independently derived Gibbs occupation variance.
At strictly free coupling the number-diagonal stress commutes with
the free Hamiltonian; one cannot simply identify its static variance
with an ordinary positive-frequency density. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeThermal
open Real Set Filter MeasureTheory Moduli.Black.Gas
open scoped BigOperators
def directionShear (θ φ:ℝ):ℝ:=(sin θ*cos φ)*(sin θ*sin φ)
def angularShear:ℝ:=∫θ in Ioo 0 π,∫φ in Ioo (-π) π,(directionShear θ φ)^2*sin θ
theorem angularPhi (φ:ℝ):cos φ^2*sin φ^2=(1-cos (4*φ))/8:=by
  rw [show 4*φ=2*(2*φ) by ring,cos_two_mul,cos_two_mul,
    show (sin φ)^2=1-(cos φ)^2 by linarith [sin_sq_add_cos_sq φ]];ring
theorem phi_mass:(∫φ in Ioo (-π) π,cos φ^2*sin φ^2)=π/4:=by
  simp_rw [angularPhi]
  rw [integral_div,integral_sub]
  · rw [integral_const,ShearPlane.angular_fourth_zero]
    simp [volume_real_Ioo_of_le (by linarith [pi_pos]:-π≤π)]
    ring
  · exact integrableOn_const (by simp)
  · have C:Continuous (fun x:ℝ=>Real.cos (4*x)):=Real.continuous_cos.comp (continuous_id.const_mul 4)
    exact (C.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
theorem theta_mass:(∫θ in Ioo (0:ℝ) π,sin θ^5)=16/15:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le pi_pos.le]
  have A:=integral_sin_pow_odd (n:=2)
  norm_num [Finset.prod_range_succ] at A;exact A
theorem angular_shear_mass:angularShear=4*π/15:=by
  unfold angularShear
  have H (θ φ:ℝ):(directionShear θ φ)^2*sin θ=sin θ^5*(cos φ^2*sin φ^2):=by unfold directionShear;ring
  simp_rw [H,integral_const_mul,phi_mass,integral_mul_const,theta_mass];ring
def ballisticSusceptibility (d T:ℝ):ℝ:=d*angularShear/(2*π)^3*
  (∫x in Ioi (0:ℝ),8*varMom false T⁻¹ x+8*varMom true T⁻¹ x)
theorem ballistic_four_fifteenths {T:ℝ} (h:0<T) (d:ℝ):
    ballisticSusceptibility d T=(4/15)*freeEnergyDensity d T:=by
  have k:0<T⁻¹:=inv_pos.mpr h
  obtain ⟨B,Be⟩:=variance_moment false k
  obtain ⟨F,Fe⟩:=variance_moment true k
  unfold ballisticSusceptibility freeEnergyDensity
  rw [angular_shear_mass,integral_add (B.const_mul _) (F.const_mul _),integral_const_mul,integral_const_mul,Be,Fe,
      mom_eq,mom_eq]
  simp only [Bool.false_eq_true,if_false,if_true]
  rw [integral_add ((bose_integrable k).const_mul _) ((fermi_integrable k).const_mul _),integral_const_mul,integral_const_mul]
  norm_num <;>ring
theorem ballistic_vs_continuum {T:ℝ} (h:0<T) (d:ℝ):
    ballisticSusceptibility d T+(2/π)*(∫Ω in Ioi (0:ℝ),continuumExcess d T Ω/Ω)=3*freeEnergyDensity d T/10:=by
  rw [ballistic_four_fifteenths h,continuum_moment h];ring
theorem diagonal_commutes {ι:Type*} [Fintype ι] [DecidableEq ι] (E S:ι→ℂ):
    Matrix.diagonal E*Matrix.diagonal S=Matrix.diagonal S*Matrix.diagonal E:=by
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1;funext i;exact mul_comm _ _
#print axioms angular_shear_mass
#print axioms ballistic_four_fifteenths
#print axioms diagonal_commutes
end AdS5CFT4.Gauge.FreeThermal

