import AdS5CFT4.Moduli.D3ShellNoiseSquareAngular
import AdS5CFT4.Moduli.D3ShellMean
import Mathlib.Probability.Moments.Variance
/-! Actual one-center harmonic Green random variable on the true
uniform S⁵ angular probability space. This is the ensemble of a
sampled center, not the spectral measure of an interacting SYM state.
The first and second moments are geometric integrals. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell.Noise
open Real Set MeasureTheory Filter Metric ProbabilityTheory
open scoped ENNReal Topology BigOperators

local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def uniform:Measure FiveSphere:=(sphereMeasure univ)⁻¹ • sphereMeasure
theorem sphere_mass_pos:0<sphereMeasure univ:=by
  rw [←ofReal_measureReal (μ:=sphereMeasure) (s:=univ),fiveSphere_area]
  exact ENNReal.ofReal_pos.mpr (by positivity)

local instance : IsProbabilityMeasure uniform where
  measure_univ:=by
    unfold uniform
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel sphere_mass_pos.ne' (measure_ne_top _ _)]

theorem uniform_integral(f:FiveSphere→ℝ):
    (∫ω,f ω ∂uniform)=(1/π^3)*(∫ω,f ω ∂sphereMeasure):=by
  rw [uniform,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  have E:(sphereMeasure univ).toReal=π^3:=fiveSphere_area
  rw [E,one_div]

theorem second_nonneg {t:ℝ}(tp:0≤t)(tl:t<1):0≤second t:=by
  have q:0<1-t^2:=by nlinarith [mul_pos (sub_pos.mpr tl) (by linarith:0<1+t)]
  unfold second
  exact div_nonneg (by nlinarith) (by positivity)

theorem angular_second {t:ℝ}(tp:0≤t)(tl:t<1):
    angularMoment (fun x=>ENNReal.ofReal ((axialG t x)^2))=
      ENNReal.ofReal ((3*π/8)*second t):=by
  unfold angularMoment
  have E(θ:ℝ):ENNReal.ofReal (sin θ^4)*ENNReal.ofReal ((axialG t (cos θ))^2)=
      ENNReal.ofReal (squareKernel t θ):=by
    rw [←ENNReal.ofReal_mul (by positivity :0≤sin θ^4)]
    unfold squareKernel axialG
    rw [div_pow,one_pow,←pow_mul]
    norm_num
    congr 1
  simp_rw [E]
  have I:IntegrableOn (squareKernel t) (Ioo 0 π):=
    ((square_cont tp tl).intervalIntegrable (μ:=volume) 0 π).1.mono_set Ioo_subset_Ioc_self
  rw [←ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ (fun θ=>by unfold squareKernel;positivity)),
      ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le pi_pos.le,half_circle_square tp tl]

theorem unit_squared_lintegral(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    (∫⁻ω:FiveSphere,ENNReal.ofReal ((unitGreen t u ω)^2) ∂sphereMeasure)=
      ENNReal.ofReal (second t)*sphereMeasure univ:=by
  simp_rw [unitGreen_eq tp u un]
  rw [actual_sphere_angular_measure u un _ (((axialG_meas t).pow_const 2).ennreal_ofReal),
    angular_second tp tl,ENNReal.ofReal_mul (by positivity :0≤3*π/8),←angularMoment_one]
  have E:area5*angularMoment (fun _=>1)=sphereMeasure univ:=by
    simpa using (actual_sphere_angular_measure u un (fun _=>1) measurable_const).symm
  calc _=ENNReal.ofReal (second t)*(area5*angularMoment (fun _=>1)):=by ac_rfl
       _=_:=by rw [E]

theorem unit_meas(u:D3Transverse)(t:ℝ):Measurable (unitGreen t u):=by
  unfold unitGreen
  fun_prop

theorem actual_second(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    Integrable (fun ω=>(unitGreen t u ω)^2) sphereMeasure ∧
    (∫ω:FiveSphere,(unitGreen t u ω)^2 ∂sphereMeasure)=π^3*second t:=by
  have H:=unit_squared_lintegral u un tp tl
  have M:Measurable (fun ω=>(unitGreen t u ω)^2):=(unit_meas u t).pow_const _
  have N:0≤ᵐ[sphereMeasure] fun ω=>(unitGreen t u ω)^2:=ae_of_all _ (fun ω=>sq_nonneg _)
  have I:Integrable (fun ω=>(unitGreen t u ω)^2) sphereMeasure:=
    ⟨M.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal N).mpr (by
      rw [H];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  refine ⟨I,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae N M.aestronglyMeasurable,H,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (second_nonneg tp tl)]
  change second t*sphereMeasure.real univ=_
  rw [fiveSphere_area]
  ring

theorem uniform_first(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    (∫ω:FiveSphere,unitGreen t u ω ∂uniform)=1:=by
  rw [uniform_integral,(actual_unit_shell u un tp tl.le).2]
  field_simp [pi_ne_zero]

theorem uniform_second(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    (∫ω:FiveSphere,(unitGreen t u ω)^2 ∂uniform)=second t:=by
  rw [uniform_integral,(actual_second u un tp tl).2]
  field_simp [pi_ne_zero]

theorem uniform_memLp(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    MemLp (unitGreen t u) 2 uniform:=by
  apply MemLp.of_bound (unit_meas u t).aestronglyMeasurable (1/(1-t)^4)
  filter_upwards with ω
  rw [unitGreen_eq tp u un,Real.norm_eq_abs,abs_of_nonneg (axialG_nonneg _ _)]
  have U:inner ℝ u ω.val≤1:=by
    have h:=real_inner_le_norm u ω.val
    rwa [un,norm_eq_of_mem_sphere ω,mul_one] at h
  have D:(1-t)^2≤1-2*t*inner ℝ u ω.val+t^2:=by nlinarith [mul_nonneg tp (sub_nonneg.mpr U)]
  have E:0<(1-t)^2:=sq_pos_of_pos (sub_pos.mpr tl)
  unfold axialG
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [show (1-t)^4=((1-t)^2)^2 by ring]
  exact pow_le_pow_left₀ E.le D 2

theorem single_variance(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    variance (unitGreen t u) uniform=second t-1:=by
  rw [variance_eq_sub (uniform_memLp u un tp tl)]
  change (∫ω,(unitGreen t u ω)^2 ∂uniform)-(_)^2=_
  rw [uniform_second u un tp tl,uniform_first u un tp tl]
  ring

#print axioms uniform_first
#print axioms uniform_second
#print axioms single_variance
end AdS5CFT4.Moduli.Multi.Shell.Noise
