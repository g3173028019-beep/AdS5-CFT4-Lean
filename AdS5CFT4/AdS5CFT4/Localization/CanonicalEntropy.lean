import AdS5CFT4.Localization.CanonicalTracefree
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
/-! # The exact dimension-entropy subtraction
At zero source the logarithmic chemical-potential minimum is attained
at log(ν/(1−ν)). This independently identifies the entropy subtracted
when one divides the antisymmetric trace by its actual dimension. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CanonicalObservable
open FermiSpectrum

theorem empty_continuum (ν z : ℝ) : continuum 0 ν z=log (1+exp z)-ν*z := by
  have h := semicircle_mass
  unfold semicircle at h
  simp only [mul_one] at h
  unfold continuum target logTest semicircle
  simp only [sqrt_zero,zero_mul,exp_zero,mul_one]
  rw [intervalIntegral.integral_mul_const,←mul_assoc,h,one_mul]

theorem entropy_bound {ν : ℝ} (h : 0<ν) (h' : ν<1) (z : ℝ) :
    binEntropy ν≤continuum 0 ν z := by
  let P := 1+exp z
  have hp : 0<P := by unfold P;positivity
  have v : 0<1-ν := by linarith
  have l₁ := log_le_sub_one_of_pos (div_pos (exp_pos z) (mul_pos h hp))
  have l₂ := log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos v hp))
  rw [log_div (exp_pos z).ne' (mul_pos h hp).ne',log_exp,log_mul h.ne' hp.ne'] at l₁
  rw [one_div,log_inv,log_mul v.ne' hp.ne'] at l₂
  have t := add_le_add (mul_le_mul_of_nonneg_left l₁ h.le) (mul_le_mul_of_nonneg_left l₂ v.le)
  have e : ν*(exp z/(ν*P)-1)+(1-ν)*(1/( (1-ν)*P)-1)=0 := by
    field_simp [v.ne',hp.ne',h.ne'];unfold P;ring
  rw [one_div] at e
  rw [e] at t
  unfold binEntropy;rw [log_inv,log_inv,empty_continuum];change _ ≤ log P-ν*z
  linarith only [t,show ν*(z-(log ν+log P))+(1-ν)*(-(log (1-ν)+log P))=
    ν*z-log P-ν*log ν-(1-ν)*log (1-ν) by ring]

theorem zero_level_entropy {ν : ℝ} (h : 0<ν) (h' : ν<1) : level 0 ν=binEntropy ν := by
  have v : 0<1-ν := by linarith
  let z := log (ν/(1-ν))
  have E : continuum 0 ν z=binEntropy ν := by
    rw [empty_continuum]
    unfold z binEntropy
    rw [exp_log (div_pos h v),show 1+ν/(1-ν)=(1-ν)⁻¹ by field_simp;ring,
      log_inv,log_div h.ne' v.ne',log_inv];ring
  apply IsLeast.csInf_eq
  exact ⟨⟨z,E⟩,by rintro _ ⟨q,rfl⟩;exact entropy_bound h h' q⟩
#print axioms zero_level_entropy
end AdS5CFT4.Localization.CanonicalObservable
