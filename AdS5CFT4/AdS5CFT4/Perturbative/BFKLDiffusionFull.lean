import AdS5CFT4.Perturbative.BFKLDiffusionCore

/-! Actual full forward n=0 spectral evolution after removal
of the exact maximal intercept. The exterior of the diffusion
window vanishes exponentially for an L¹ impact profile.
The change of spectral variable uses the true Haar measure. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter MeasureTheory Set
open scoped Topology

def modeDensity(A:ℝ→ℝ)(R b ν:ℝ):ℝ:=
  A ν*exp (-R^2*spectralDeficit ν)*cos (b*R*ν)
def nearDensity(A:ℝ→ℝ)(R b ν:ℝ):ℝ:=
  if |ν|≤1 then modeDensity A R b ν else 0
def farDensity(A:ℝ→ℝ)(R b ν:ℝ):ℝ:=
  if 1 < |ν| then modeDensity A R b ν else 0

theorem mode_meas {A:ℝ→ℝ}(M:Measurable A)(R b:ℝ):Measurable (modeDensity A R b):=by
  unfold modeDensity
  exact (M.mul (Real.continuous_exp.measurable.comp (measurable_const.mul spectral_deficit_meas))).mul
    ((continuous_cos.comp (continuous_const.mul continuous_id)).measurable)

theorem mode_norm_le {A:ℝ→ℝ}(R b ν:ℝ):|modeDensity A R b ν|≤|A ν|:=by
  have H:exp (-R^2*spectralDeficit ν)≤1:=exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (deficit_nonneg _))
  unfold modeDensity
  rw [abs_mul,abs_mul,abs_of_nonneg (exp_pos _).le]
  calc _≤(|A ν| *1)*1:=mul_le_mul (mul_le_mul_of_nonneg_left H (abs_nonneg _)) (abs_cos_le_one _) (abs_nonneg _) (by positivity)
       _=_:=by ring

theorem mode_integrable {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)(R b:ℝ):Integrable (modeDensity A R b):=
  I.norm.mono' (mode_meas M R b).aestronglyMeasurable (ae_of_all _ (fun ν=>by
    simpa only [Real.norm_eq_abs] using mode_norm_le (A:=A) R b ν))

theorem near_integrable {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)(R b:ℝ):Integrable (nearDensity A R b):=by
  let S: Set ℝ:={x | |x|≤1}
  have MS:MeasurableSet S:=measurableSet_le (continuous_abs.measurable) measurable_const
  have E:nearDensity A R b=S.indicator (modeDensity A R b):=by
    funext ν
    unfold nearDensity S Set.indicator
    rfl
  rw [E]
  exact (mode_integrable M I R b).indicator MS

theorem far_integrable {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)(R b:ℝ):Integrable (farDensity A R b):=by
  let S: Set ℝ:={x | 1 < |x|}
  have MS:MeasurableSet S:=measurableSet_lt measurable_const (continuous_abs.measurable)
  have E:farDensity A R b=S.indicator (modeDensity A R b):=by
    funext ν
    unfold farDensity S Set.indicator
    rfl
  rw [E]
  exact (mode_integrable M I R b).indicator MS

theorem actual_spectral_scaling(A:ℝ→ℝ){R:ℝ}(P:0<R)(b:ℝ):
    (∫x:ℝ,scaledCore A R b x)=R*(∫ν:ℝ,nearDensity A R b ν):=by
  have E:scaledCore A R b=(fun x=>nearDensity A R b (R⁻¹*x)):=by
    funext x
    unfold scaledCore nearDensity
    rw [show R⁻¹*x=x/R by ring]
    split_ifs
    · unfold modeDensity
      rw [show b*R*(x/R)=b*x by field_simp [P.ne']]
    · rfl
  rw [E,Measure.integral_comp_mul_left (nearDensity A R b) R⁻¹,inv_inv,abs_of_pos P,smul_eq_mul]

theorem actual_far_bound {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)(R b:ℝ):
    |∫ν:ℝ,farDensity A R b ν|≤exp (-(16/5)*R^2)*(∫ν:ℝ,|A ν|):=by
  have E:∀ᵐ ν:ℝ ∂volume,‖farDensity A R b ν‖≤exp (-(16/5)*R^2)*|A ν|:=by
    apply ae_of_all
    intro ν
    unfold farDensity
    split_ifs with H
    · unfold modeDensity
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (exp_pos _).le]
      have W:exp (-R^2*spectralDeficit ν)≤exp (-(16/5)*R^2):=by
        apply exp_le_exp.mpr
        have J:=mul_le_mul_of_nonneg_left (deficit_outer _ H.le) (sq_nonneg R)
        linarith
      calc _≤(|A ν| *exp (-(16/5)*R^2))*1:=
           mul_le_mul (mul_le_mul_of_nonneg_left W (abs_nonneg _)) (abs_cos_le_one _) (abs_nonneg _) (by positivity)
           _=_:=by ring
    · rw [norm_zero];positivity
  have EI:Integrable (fun ν:ℝ=>exp (-(16/5)*R^2)*|A ν|):=by
    simpa only [Real.norm_eq_abs] using I.norm.const_mul (exp (-(16/5)*R^2))
  have J:‖∫ν:ℝ,farDensity A R b ν‖≤∫ν:ℝ,exp (-(16/5)*R^2)*|A ν|:=
    norm_integral_le_of_norm_le EI E
  rw [Real.norm_eq_abs,integral_const_mul] at J
  exact J

theorem far_integral_vanish {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)(b:ℝ):
    Tendsto (fun R:ℝ=>R*(∫ν:ℝ,farDensity A R b ν)) atTop (𝓝 0):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs,sub_zero]
  let C:=∫ν:ℝ,|A ν|
  have C0:0≤C:=integral_nonneg (fun ν=>abs_nonneg _)
  apply squeeze_zero' (g:=fun R:ℝ=>C*(R*exp (-(16/5)*R))) (Eventually.of_forall (fun R=>abs_nonneg _))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R P
    have P0:0≤R:=zero_le_one.trans P
    rw [abs_mul,abs_of_nonneg P0]
    have G:exp (-(16/5)*R^2)≤exp (-(16/5)*R):=by
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg P0 (sub_nonneg.mpr P)]
    calc _≤R*(exp (-(16/5)*R^2)*C):=mul_le_mul_of_nonneg_left (actual_far_bound M I R b) P0
         _≤R*(exp (-(16/5)*R)*C):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right G C0) P0
         _=_:=by ring
  · have J:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (16/5) (by norm_num)
    simpa only [Real.rpow_one,mul_zero,neg_mul] using J.const_mul C

theorem full_diffusion_integral {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)
    (H:ContinuousAt A 0){C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C)(b:ℝ):
    Tendsto (fun R:ℝ=>R*(∫ν:ℝ,modeDensity A R b ν)) atTop
      (𝓝 (∫x:ℝ,A 0*exp (-diffusionConstant*x^2)*cos (b*x))):=by
  have T:=(scaled_core_integral M H C0 B b).add (far_integral_vanish M I b)
  have E:(fun R:ℝ=>(∫x:ℝ,scaledCore A R b x)+R*(∫ν:ℝ,farDensity A R b ν))=ᶠ[atTop]
      (fun R=>R*(∫ν:ℝ,modeDensity A R b ν)):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
    rw [actual_spectral_scaling A P b,←mul_add,←integral_add (near_integrable M I R b) (far_integrable M I R b)]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro ν
    change nearDensity A R b ν+farDensity A R b ν=modeDensity A R b ν
    unfold nearDensity farDensity
    by_cases V:|ν|≤1
    · rw [if_pos V,if_neg (not_lt_of_ge V),add_zero]
    · rw [if_neg V,if_pos (lt_of_not_ge V),zero_add]
  simpa only [add_zero] using T.congr' E

#print axioms actual_spectral_scaling
#print axioms full_diffusion_integral
end AdS5CFT4.Perturbative.Regge
