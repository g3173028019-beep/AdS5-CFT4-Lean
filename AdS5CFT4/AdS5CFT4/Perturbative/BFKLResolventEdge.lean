import AdS5CFT4.Perturbative.BFKLResolventCore

/-! Full actual n=0 positive-real intercept edge. The
large-scaling limit keeps the genuine continuum denominator
on the whole spectral line, with no replacement outside
the controlled local window. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter MeasureTheory Set
open scoped Topology

def resMode(A:ℝ→ℝ)(R ν:ℝ):ℝ:=A ν/(1+R^2*spectralDeficit ν)
def nearRes(A:ℝ→ℝ)(R ν:ℝ):ℝ:=if |ν|≤1 then resMode A R ν else 0
def farRes(A:ℝ→ℝ)(R ν:ℝ):ℝ:=if 1 < |ν| then resMode A R ν else 0

theorem res_mode_L1 {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)(R:ℝ):Integrable (resMode A R):=by
  apply I.norm.mono'
  · exact (M.div (measurable_const.add (measurable_const.mul spectral_deficit_meas))).aestronglyMeasurable
  · apply ae_of_all
    intro ν
    unfold resMode
    have E:1≤1+R^2*spectralDeficit ν:=by nlinarith [mul_nonneg (sq_nonneg R) (deficit_nonneg ν)]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_nonneg (show 0≤1+R^2*spectralDeficit ν by linarith)]
    exact div_le_self (abs_nonneg _) E

theorem near_res_L1 {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)(R:ℝ):Integrable (nearRes A R):=by
  let S: Set ℝ:={x | |x|≤1}
  have MS:MeasurableSet S:=measurableSet_le (continuous_abs.measurable) measurable_const
  have E:nearRes A R=S.indicator (resMode A R):=by funext ν;rfl
  rw [E]
  exact (res_mode_L1 M I R).indicator MS

theorem far_res_L1 {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)(R:ℝ):Integrable (farRes A R):=by
  let S: Set ℝ:={x | 1 < |x|}
  have MS:MeasurableSet S:=measurableSet_lt measurable_const (continuous_abs.measurable)
  have E:farRes A R=S.indicator (resMode A R):=by funext ν;rfl
  rw [E]
  exact (res_mode_L1 M I R).indicator MS

theorem res_near_scale(A:ℝ→ℝ){R:ℝ}(P:0<R):
    (∫x:ℝ,resCore A R x)=R*(∫ν:ℝ,nearRes A R ν):=by
  have E:resCore A R=(fun x=>nearRes A R (R⁻¹*x)):=by
    funext x
    unfold resCore nearRes resMode
    rw [show R⁻¹*x=x/R by ring]
  rw [E,Measure.integral_comp_mul_left (nearRes A R) R⁻¹,inv_inv,abs_of_pos P,smul_eq_mul]

theorem res_far_bound {A:ℝ→ℝ}(I:Integrable A){R:ℝ}(P:0<R):
    |∫ν:ℝ,farRes A R ν|≤R⁻¹^2*(∫ν:ℝ,|A ν|):=by
  have EI:Integrable (fun ν:ℝ=>R⁻¹^2*|A ν|):=by simpa only [Real.norm_eq_abs] using I.norm.const_mul (R⁻¹^2)
  have E:∀ᵐ ν:ℝ ∂volume,‖farRes A R ν‖≤R⁻¹^2*|A ν|:=by
    apply ae_of_all
    intro ν
    unfold farRes
    split_ifs with H
    · unfold resMode
      have Q:0<1+R^2*spectralDeficit ν:=by positivity [deficit_nonneg ν]
      have J:=mul_le_mul_of_nonneg_left (deficit_outer _ H.le) (sq_nonneg R)
      rw [Real.norm_eq_abs,abs_div,abs_of_pos Q,inv_pow,show (R^2)⁻¹*|A ν|=|A ν|/R^2 by ring]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos P) (by linarith)
    · rw [norm_zero];positivity
  have J:‖∫ν:ℝ,farRes A R ν‖≤∫ν:ℝ,R⁻¹^2*|A ν|:=norm_integral_le_of_norm_le EI E
  rwa [Real.norm_eq_abs,integral_const_mul] at J

theorem far_res_vanish {A:ℝ→ℝ}(I:Integrable A):
    Tendsto (fun R:ℝ=>R*(∫ν:ℝ,farRes A R ν)) atTop (𝓝 0):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs,sub_zero]
  let C:=∫ν:ℝ,|A ν|
  apply squeeze_zero' (g:=fun R:ℝ=>R⁻¹*C) (Eventually.of_forall (fun R=>abs_nonneg _))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
    rw [abs_mul,abs_of_pos P]
    calc _≤R*(R⁻¹^2*C):=mul_le_mul_of_nonneg_left (res_far_bound I P) P.le
         _=_:=by field_simp [P.ne']
  · simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).mul_const C

theorem res_full_integral {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)
    (H:ContinuousAt A 0){C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C):
    Tendsto (fun R:ℝ=>R*(∫ν:ℝ,resMode A R ν)) atTop
      (𝓝 (A 0*(π/sqrt diffusionConstant))):=by
  have T:=(res_core_integral M H C0 B).add (far_res_vanish I)
  have E:(fun R:ℝ=>(∫x:ℝ,resCore A R x)+R*(∫ν:ℝ,farRes A R ν))=ᶠ[atTop]
      (fun R=>R*(∫ν:ℝ,resMode A R ν)):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
    rw [res_near_scale A P,←mul_add,←integral_add (near_res_L1 M I R) (far_res_L1 M I R)]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro ν
    change nearRes A R ν+farRes A R ν=resMode A R ν
    unfold nearRes farRes
    by_cases V:|ν|≤1
    · rw [if_pos V,if_neg (not_lt_of_ge V),add_zero]
    · rw [if_neg V,if_pos (lt_of_not_ge V),zero_add]
  simpa only [add_zero] using T.congr' E

def actualResolvent(A:ℝ→ℝ)(μ:ℝ):ℝ:=(∫ν:ℝ,A ν/(μ+spectralDeficit ν))/(2*π)

theorem actual_res_scale(A:ℝ→ℝ){μ:ℝ}(P:0<μ):
    sqrt μ*actualResolvent A μ=(sqrt μ)⁻¹*(∫ν:ℝ,resMode A (sqrt μ)⁻¹ ν)/(2*π):=by
  let r:=sqrt μ
  have R:0<r:=sqrt_pos.mpr P
  have R2:r^2=μ:=sq_sqrt P.le
  have E:(fun ν:ℝ=>r*(A ν/(μ+spectralDeficit ν)))=(fun ν=>r⁻¹*resMode A r⁻¹ ν):=by
    funext ν
    have N:0<μ+spectralDeficit ν:=add_pos_of_pos_of_nonneg P (deficit_nonneg ν)
    unfold resMode
    have L:0<1+r⁻¹^2*spectralDeficit ν:=by positivity [deficit_nonneg ν]
    field_simp [R.ne',N.ne',L.ne']
    rw [R2]
    field_simp [N.ne']
  change r*actualResolvent A μ=r⁻¹*(∫ν:ℝ,resMode A r⁻¹ ν)/(2*π)
  unfold actualResolvent
  rw [←mul_div_assoc,←integral_const_mul,E,integral_const_mul]

theorem real_resolvent_edge {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)
    (H:ContinuousAt A 0){C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C):
    Tendsto (fun μ:ℝ=>sqrt μ*actualResolvent A μ) (𝓝[>] 0) (𝓝 (A 0/(2*sqrt diffusionConstant))):=by
  have R:Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_sqrt.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds:𝓝[>] 0≤𝓝 (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with μ P
      exact sqrt_pos.mpr P
  have J:=(res_full_integral M I H C0 B).div_const (2*π) |>.comp (tendsto_inv_nhdsGT_zero.comp R)
  have K:(fun μ:ℝ=>(sqrt μ)⁻¹*(∫ν:ℝ,resMode A (sqrt μ)⁻¹ ν)/(2*π))=ᶠ[𝓝[>] 0]
      (fun μ=>sqrt μ*actualResolvent A μ):=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with μ P
    exact (actual_res_scale A P).symm
  have E:A 0*(π/sqrt diffusionConstant)/(2*π)=A 0/(2*sqrt diffusionConstant):=by
    field_simp [pi_ne_zero,(sqrt_pos.mpr diff_constant_pos).ne']
  rw [E] at J
  exact J.congr' K

#print axioms res_full_integral
#print axioms real_resolvent_edge
end AdS5CFT4.Perturbative.Regge
