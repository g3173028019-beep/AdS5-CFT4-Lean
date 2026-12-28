import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic
/-! # The exact two-dimensional recoil antenna
Reconstruction of the pre-failure checked endpoint. Angular averaging is
the J₀ characteristic, not the sharp momentum veto; the actual arcsine
Fourier transform yields the large impact decay. Independent Poisson
emissions exponentiate this real–virtual difference. -/
open Real MeasureTheory Filter Set
open scoped Topology FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.RecoilAzimuth
open Polynomial.Chebyshev
def J(s:ℝ):=1/π*∫θ in (0:ℝ)..π,cos (s*cos θ)
theorem zero:J 0=1:=by simp [J,pi_ne_zero]
theorem bounds(s:ℝ):0≤1-J s ∧ 1-J s≤2 ∧ 1-J s≤s^2/2:=by
  have E:IntervalIntegrable (fun θ:ℝ↦cos (s*cos θ)) volume 0 π:=(by fun_prop : Continuous (fun θ:ℝ↦cos (s*cos θ))).intervalIntegrable _ _
  have P:0≤π:=pi_pos.le
  have U:=intervalIntegral.integral_mono_on P E (intervalIntegrable_const (c:=(1:ℝ))) (fun x _↦cos_le_one (s*cos x))
  have L:=intervalIntegral.integral_mono_on P (intervalIntegrable_const (c:=(-1:ℝ))) E (fun x _↦neg_one_le_cos (s*cos x))
  have D:=intervalIntegral.integral_mono_on P (intervalIntegrable_const (c:=1-s^2/2)) E (fun x _↦by
    have H:cos x^2≤1:=by nlinarith [abs_cos_le_one x,abs_nonneg (cos x),sq_abs (cos x)]
    have K:=one_sub_sq_div_two_le_cos (x:=s*cos x)
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr H)])
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul,mul_one,mul_neg_one] at U L D
  unfold J;constructor
  · apply sub_nonneg.mpr;rw [one_div,mul_comm,←div_eq_mul_inv,div_le_iff₀ pi_pos];simpa using U
  constructor
  · rw [one_div,mul_comm,←div_eq_mul_inv];apply (sub_le_comm).mpr;rw [show 1-2=(-1:ℝ) by norm_num,le_div_iff₀ pi_pos];simpa [neg_mul] using L
  · rw [one_div,mul_comm,←div_eq_mul_inv];apply (sub_le_comm).mpr;rw [le_div_iff₀ pi_pos];nlinarith
def rho:ℝ→ℝ:=(Ioc (-1:ℝ) 1).indicator (fun x↦√(1-x^2)⁻¹)
theorem rho_integrable:Integrable rho volume:=by
  unfold rho;rw [integrable_indicator_iff measurableSet_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ)≤1)).mp intervalIntegrable_sqrt_one_sub_sq_inv
theorem arcsine(s:ℝ):
    (∫θ in (0:ℝ)..π,cos (s*cos θ))=∫v,cos (s*v)*rho v:=by
  rw [←integral_measureT_eq_integral_cos (f:=fun v:ℝ↦cos (s*v)),integral_measureT,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae;apply ae_of_all;intro v
  by_cases H:v∈Ioc (-1:ℝ) 1 <;>simp [rho,H]
theorem decay:Tendsto J atTop (𝓝 0):=by
  have C:Integrable (fun v↦(rho v:ℂ)) volume:=Complex.ofRealCLM.integrable_comp rho_integrable
  have T: Tendsto (fun s:ℝ↦s/(2*π)) atTop (cocompact ℝ):=
    (tendsto_id.atTop_div_const (by positivity : 0<2*π)).mono_right atTop_le_cocompact
  have H:=(Complex.continuous_re.continuousAt.tendsto (x:=(0:ℂ))).comp
    ((Real.zero_at_infty_fourier (fun v↦(rho v:ℂ))).comp T)
  have V(s:ℝ):(𝓕 (fun v↦(rho v:ℂ)) (s/(2*π))).re=∫v,cos (s*v)*rho v:=by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have I:Integrable (fun v:ℝ↦Complex.exp ((-2*π*v*(s/(2*π)):ℝ)*Complex.I)*(rho v:ℂ)) volume:=by
      apply C.norm.mono' ((by fun_prop : Continuous (fun v:ℝ↦Complex.exp ((-2*π*v*(s/(2*π)):ℝ)*Complex.I))).aestronglyMeasurable.mul C.aestronglyMeasurable)
      filter_upwards with v;change ‖Complex.exp ((-2*π*v*(s/(2*π)):ℝ)*Complex.I)*(rho v:ℂ)‖≤‖(rho v:ℂ)‖
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    have R:∀v:ℝ, -2*π*v*(s/(2*π))= -(s*v):=by intro v;field_simp [pi_ne_zero] <;>ring
    change (∫v:ℝ,Complex.exp ((-2*π*v*(s/(2*π)):ℝ)*Complex.I)*(rho v:ℂ)).re=_
    have Rint:=integral_re I
    change (∫v:ℝ,(Complex.exp ((-2*π*v*(s/(2*π)):ℝ)*Complex.I)*(rho v:ℂ)).re)=(∫v:ℝ,Complex.exp ((-2*π*v*(s/(2*π)):ℝ)*Complex.I)*(rho v:ℂ)).re at Rint
    rw [←Rint]
    apply integral_congr_ae;apply ae_of_all;intro v;dsimp only;rw [R,Complex.mul_re,Complex.exp_ofReal_mul_I_re,cos_neg]
    simp
  have K:Tendsto (fun s:ℝ↦1/π*(𝓕 (fun v↦(rho v:ℂ)) (s/(2*π))).re) atTop (𝓝 ((1/π)*0)):=H.const_mul _
  change Tendsto (fun s:ℝ↦1/π*∫θ in (0:ℝ)..π,cos (s*cos θ)) atTop (𝓝 0)
  simpa only [mul_zero,V,←arcsine] using K
theorem poisson (ν s:ℝ):Real.exp (-ν)*(∑' n:ℕ,(ν*J s)^n/(n.factorial:ℝ))=Real.exp (-ν*(1-J s)):=by
  rw [(NormedSpace.expSeries_div_hasSum_exp (ν*J s)).tsum_eq,←Real.exp_eq_exp_ℝ,←Real.exp_add];congr 1;ring
#print axioms bounds
#print axioms decay
#print axioms poisson
end AdS5CFT4.SUSY.RecoilAzimuth
