import AdS5CFT4.Localization.CurvatureTiltDampedGeom
import AdS5CFT4.Localization.CurvatureTiltOriginLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! Removing the true radial regulator in the derivative
integral. On a sufficiently short positive angle interval
the explicit Poisson denominator provides an integrable
uniform bound, including the approaching endpoint at zero. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureTiltKernel

def limitSlope(u φ:ℝ):ℂ:=
  2*I*(Complex.exp ((2*φ*u:ℝ):ℂ)-1)*(Real.cos φ:ℂ)/(Real.sin φ:ℂ)

lemma den_one {t:ℝ}(T:0<t)(T1:t≤π/2):0<den 1 t:=by
  unfold den
  have S:=Real.sin_pos_of_pos_of_lt_pi T (by linarith [Real.pi_pos])
  norm_num
  positivity

lemma slope_point_limit(u t:ℝ)(T:0<t)(T1:t≤π/2):
    Tendsto (fun r:ℝ=>slopeD r u t) (𝓝[<] (1:ℝ)) (𝓝 (limitSlope u t)):=by
  have D:Continuous (fun r:ℝ=>(den r t:ℂ)):=by unfold den;fun_prop
  have DN:(den 1 t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (den_one T T1).ne'
  have V:ContinuousAt (fun r:ℝ=>(den r t:ℂ)⁻¹) 1:=D.continuousAt.inv₀ DN
  have N:Continuous (fun r:ℝ=>2*I*(r:ℂ)*(Real.sin (2*t):ℂ)):=
    (Complex.continuous_ofReal.const_mul (2*I)).mul_const _
  have C:ContinuousAt (fun r:ℝ=>geom r t) 1:=by
    unfold geom
    simp only [div_eq_mul_inv]
    exact N.continuousAt.mul V
  have W:ContinuousAt (fun r:ℝ=>slopeD r u t) 1:=by
    unfold slopeD
    exact continuousAt_const.mul C
  have E:slopeD 1 u t=limitSlope u t:=by
    unfold slopeD geom den limitSlope
    rw [Real.sin_two_mul]
    push_cast
    norm_num
    have S:(Real.sin t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi T (by linarith [Real.pi_pos])).ne'
    field_simp [S]
    ring
  rw [←E]
  exact W.tendsto.mono_left nhdsWithin_le_nhds

lemma slope_norm(r u t:ℝ)(R:0≤r)(R1:r<1):
    ‖slopeD r u t‖=4 * |Real.exp (2*t*u)-1| * r * |Real.sin (2*t)|/den r t:=by
  unfold slopeD geom
  rw [←Complex.ofReal_exp]
  simp only [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_I,mul_one,←Complex.ofReal_one,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R,
    abs_of_pos (den_pos R R1 t)]
  ring

theorem uniform_slope_bound(r u t:ℝ)(R:0≤r)(R1:r<1)(T:0<t)(T1:t≤π/2)
    (U:|2*t*u|≤1):‖slopeD r u t‖≤4*π * |u|:=by
  rw [slope_norm r u t R R1]
  have S:=Real.sin_pos_of_pos_of_lt_pi T (by linarith [Real.pi_pos])
  have E:|Real.exp (2*t*u)-1|≤4*t * |u|:=by
    apply (Real.abs_exp_sub_one_le U).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),abs_of_pos T]
    exact le_of_eq (by ring)
  have W:|Real.sin (2*t)|≤2*Real.sin t:=by
    rw [Real.sin_two_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_pos S]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (by positivity:0≤2*Real.sin t)
  by_cases Z:r=0
  · rw [Z]
    simp
    positivity
  have Rpos:0<r:=lt_of_le_of_ne R (Ne.symm Z)
  have DEN:4*r*Real.sin t^2≤den r t:=by unfold den;linarith [sq_nonneg (1-r)]
  calc
    _≤4*(4*t * |u|)*r*(2*Real.sin t)/den r t:=by
      apply div_le_div_of_nonneg_right _ (den_pos R R1 t).le
      apply mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left E (by norm_num)) R) W
        (abs_nonneg _) (by positivity)
    _≤4*(4*t * |u|)*r*(2*Real.sin t)/(4*r*Real.sin t^2):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) DEN
    _=8*t * |u|/Real.sin t:=by field_simp [Rpos.ne',S.ne'];ring
    _≤4*π * |u|:=by
      apply (div_le_iff₀ S).mpr
      have L:=Real.mul_le_sin T.le T1
      have Q:=mul_le_mul_of_nonneg_left L (show 0≤4*π * |u| by positivity)
      have J:4*π * |u| *(2/π*t)=8*t * |u|:=by field_simp [Real.pi_pos.ne'];ring
      rw [J] at Q
      exact Q

theorem actual_slope_integral_limit(u φ:ℝ)(P:0<φ)(P1:φ≤π/2)(U:2*φ * |u|≤1):
    Tendsto (fun r:ℝ=>∫t in (0:ℝ)..φ,slopeD r u t)
      (𝓝[<] (1:ℝ)) (𝓝 (∫t in (0:ℝ)..φ,limitSlope u t)):=by
  simp_rw [intervalIntegral.integral_of_le P.le]
  apply tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioc (0:ℝ) φ)) (bound:=fun _=>4*π * |u|)
  · filter_upwards [near_radial] with r R
    exact (slope_cont r u R.1 R.2).aestronglyMeasurable
  · filter_upwards [near_radial] with r R
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
    have H:|2*t*u|≤1:=by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),abs_of_pos T.1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left T.2 (by norm_num)) (abs_nonneg _)).trans U
    exact uniform_slope_bound r u t R.1 R.2 T.1 (T.2.trans P1) H
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
    exact slope_point_limit u t T.1 (T.2.trans P1)

#print axioms uniform_slope_bound
#print axioms actual_slope_integral_limit
end AdS5CFT4.Localization.CurvatureTiltKernel
