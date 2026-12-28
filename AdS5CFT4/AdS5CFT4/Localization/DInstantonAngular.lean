import AdS5CFT4.Localization.InstantonPartialWaves
import AdS5CFT4.Localization.DInstantonProduct
import AdS5CFT4.Protected.RoundFiveLinear
/-! # The zonal angular projection is the actual gauge χ measure at finite N
For an arbitrary orientation ν, represent the *real* 6-vector inner
product by its actual three complex coordinates and their conjugates.
All even moments then follow from the independently integrated spherical
Gaussian moments, not from an assumed KK selection rule. -/
open Real MeasureTheory Matrix Complex
open scoped ComplexConjugate BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DInstantonAngular
open AdS5CFT4.Protected AdS5CFT4.Moduli InstantonComplexSphere InstantonPartialWaves InstantonChi
open DInstantonProduct InstantonChiSphere
def pol (ν:FiveSphere):RoundFive.Flavor:=fun i ↦conj (pack ν.val i)/2
theorem direction (ν ω:FiveSphere):RoundFive.mixedField (pol ν) (pol ν) (image ω)=(cosAngle ω ν:ℂ) := by
  have C2:conj (2:ℂ)=2:=by simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal (2:ℝ)
  change (∑i,conj (pack ν.val i)/2*pack ω.val i)+conj (∑i,conj (pack ν.val i)/2*pack ω.val i)=(cosAngle ω ν:ℂ)
  simp only [Fin.sum_univ_three,cosAngle,transverseDot,Fin.sum_univ_six]
  unfold pack pair;simp [PiLp.toLp_apply,Complex.conj_ofReal,C2];push_cast;ring_nf;norm_num [Complex.I_sq,C2] <;>ring
theorem variance (ν:FiveSphere):RoundFive.covariance (pol ν) (pol ν)=1/4 := by
  have C2:conj (2:ℂ)=2:=by simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal (2:ℝ)
  have term (z:ℂ): conj z/2*conj (conj z/2) = ((‖z‖^2/4:ℝ):ℂ) := by
    rw [map_div₀,C2,starRingEnd_self_apply];push_cast;rw [←Complex.conj_mul'];ring
  have H:(∑i,‖pack ν.val i‖^2)=1 := by
    rw [←PiLp.norm_sq_eq_of_L2,←(show iso ν.val=pack ν.val from rfl),iso.norm_map,mem_sphere_zero_iff_norm.mp ν.property,one_pow]
  simp only [RoundFive.covariance,pol,term,←Complex.ofReal_sum,←Finset.sum_div,H];push_cast;ring
theorem even_moment (ν:FiveSphere) (j:ℕ) :
    ((∫ω:FiveSphere,cosAngle ω ν^(2*j) ∂sphereMeasure)/π^3)=
      ((2*j).choose j:ℝ)*(2/(j+2).factorial)*(j.factorial:ℝ)*(1/4)^j := by
  have M:=RoundFive.powerMean (pol ν) (pol ν) j
  rw [variance,RoundFive.mean,←area_transport.integral_comp image.measurableEmbedding] at M
  simp_rw [direction,←Complex.ofReal_pow,integral_complex_ofReal] at M
  apply Complex.ofReal_injective
  push_cast;unfold RoundFive.radialMultiplier at M
  simpa only [div_eq_mul_inv,inv_pow,mul_comm,mul_left_comm,mul_assoc] using M
theorem gauge_variance {ρ:ℝ} (h:0<ρ) (n:ℕ) (ν:FiveSphere):
    cartesian n ρ (fun ω ↦cosAngle ω ν^2) (fun _ ↦1)/cartesian n ρ (fun _ ↦1) (fun _ ↦1)=1/6 ∧
    cartesian n ρ (fun ω ↦cosAngle ω ν^4) (fun _ ↦1)/cartesian n ρ (fun _ ↦1) (fun _ ↦1)=1/16 := by
  simp only [angular_exact h]
  constructor
  · convert even_moment ν 1 using 1 <;>norm_num [Nat.factorial,Nat.choose]
  · convert even_moment ν 2 using 1 <;>norm_num [Nat.factorial,Nat.choose]
#print axioms even_moment
#print axioms gauge_variance
end AdS5CFT4.Localization.DInstantonAngular


