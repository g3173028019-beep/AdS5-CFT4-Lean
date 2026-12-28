import AdS5CFT4.Perturbative.BFKLPhysicalMode

/-! # A sharp forward intercept even against angular competitors

For any normalized continuous test mode with real amplitude ≤ |z| and
convergent evolution integral (in particular the real projection of a
unit phase at the reference dipole), the real-virtual kernel has its
unique maximum on the positive |z| mode. No decomposition into angular
harmonics or assumption about completeness of a spectral basis enters. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real MeasureTheory Filter
def unitKernel (F:ℂ→ℝ) (z:ℂ):=(F z+F (1-z)-F 1)/(‖z‖^2*‖1-z‖^2)
def topMode (z:ℂ):=‖z‖

theorem highest_read:Integrable (unitKernel topMode) ∧
    (∫z:ℂ,unitKernel topMode z)/(2*π)=4*log 2:=by
  have E:unitKernel topMode=dipole (test 0 0):=by funext z;simp [unitKernel,topMode,dipole,state,test]
  rw [E];simpa [(leading_intercept 0).2.mpr rfl] using unit_action 0 0

theorem angular_extremum {F:ℂ→ℝ} (U:F 1=1) (A:∀z,F z≤‖z‖) (C:Continuous F) (I:Integrable (unitKernel F)):
    (∫z:ℂ,unitKernel F z)/(2*π)≤4*log 2 ∧
    ((∫z:ℂ,unitKernel F z)/(2*π)=4*log 2 ↔ F=topMode):=by
  obtain ⟨J,K⟩:=highest_read
  have P:∀z,unitKernel F z≤unitKernel topMode z:=by
    intro z;simp only [unitKernel,U,topMode,norm_one]
    apply div_le_div_of_nonneg_right (by linarith [A z,A (1-z)]) (by positivity)
  rw [←K];constructor
  · exact div_le_div_of_nonneg_right (integral_mono I J P) (by positivity)
  constructor
  · intro H
    have E:unitKernel F=ᵐ[volume]unitKernel topMode:=(integral_eq_iff_of_ae_le I J (Eventually.of_forall P)).mp
      ((div_left_inj₀ (by positivity:2*π≠0)).mp H)
    apply (C.ae_eq_iff_eq volume continuous_norm).mp
    filter_upwards [E,volume.ae_ne (0:ℂ),volume.ae_ne (1:ℂ)] with z h A0 A1
    simp only [unitKernel,U,topMode,norm_one] at h ⊢
    have N:‖z‖^2*‖1-z‖^2≠0:=by
      have U0:=norm_ne_zero_iff.mpr A0
      have U1:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr A1.symm : 1-z≠0)
      exact mul_ne_zero (pow_ne_zero _ U0) (pow_ne_zero _ U1)
    have h':= (div_left_inj₀ N).mp h
    linarith [A z,A (1-z)]
  · rintro rfl;rfl

end AdS5CFT4.Perturbative.Regge
#print axioms AdS5CFT4.Perturbative.Regge.angular_extremum
