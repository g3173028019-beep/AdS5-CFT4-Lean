import AdS5CFT4.Perturbative.BFKLComplexEdgeBound

/-! Actual local continuum of the original complex BFKL resolvent
at any fixed nonzero ray parameter in the closed right half-plane.
The quadratic replacement is justified only after real dominated scaling. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Complex Filter MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def complexResMode(A:ℝ→ℝ)(z:ℂ)(R ν:ℝ):ℂ:=
  (A ν:ℂ)*(z+((R^2*spectralDeficit ν:ℝ):ℂ))⁻¹

def complexResCore(A:ℝ→ℝ)(z:ℂ)(R x:ℝ):ℂ:=
  if |x/R|≤1 then complexResMode A z R (x/R) else 0

theorem complex_res_mode_meas{A:ℝ→ℝ}(M:Measurable A)(z:ℂ)(R:ℝ):
    Measurable (complexResMode A z R):=by
  unfold complexResMode
  exact (Complex.continuous_ofReal.measurable.comp M).mul
    ((measurable_const.add (Complex.continuous_ofReal.measurable.comp (measurable_const.mul spectral_deficit_meas))).inv)

theorem complex_res_core_meas{A:ℝ→ℝ}(M:Measurable A)(z:ℂ)(R:ℝ):
    Measurable (complexResCore A z R):=by
  unfold complexResCore
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_id.div_const R)) measurable_const)
    ((complex_res_mode_meas M z R).comp (measurable_id.div_const R)) measurable_const

theorem complex_res_core_bound{A:ℝ→ℝ}{z:ℂ}(Z:z≠0)(H:0≤z.re)
    {C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C){R:ℝ}(P:0<R)(x:ℝ):
    ‖complexResCore A z R x‖≤(C*complexCap z)/(1+(16/5)*x^2):=by
  have K:0≤complexCap z:=(complexCap_pos Z).le
  unfold complexResCore
  split_ifs with W
  · unfold complexResMode
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have T:=complex_ray_inv_bound Z H (show 0≤R^2*spectralDeficit (x/R) by positivity [deficit_nonneg (x/R)])
    have J:=mul_le_mul_of_nonneg_left (deficit_inner _ W) (sq_nonneg R)
    rw [show R^2*(16/5*(x/R)^2)=16/5*x^2 by field_simp [P.ne'] <;>ring] at J
    calc
      _≤C*(complexCap z/(1+R^2*spectralDeficit (x/R))):=mul_le_mul (B _) T (norm_nonneg _) C0
      _≤C*(complexCap z/(1+(16/5)*x^2)):=mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left K (by positivity) (by linarith)) C0
      _=_:=by ring
  · rw [norm_zero];positivity

theorem complex_res_core_limit{A:ℝ→ℝ}(H:ContinuousAt A 0){z:ℂ}(Z:z≠0)(Z0:0≤z.re)(x:ℝ):
    Tendsto (fun R:ℝ=>complexResCore A z R x) atTop
      (𝓝 ((A 0:ℂ)*quadraticComplex z diffusionConstant x)):=by
  have U:∀ᶠ R:ℝ in atTop,|x/R|≤1:=by
    filter_upwards [eventually_ge_atTop (max 1 |x|)] with R T
    have P:0<R:=lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans T)
    rw [abs_div,abs_of_pos P]
    exact (div_le_iff₀ P).mpr (by simpa using (le_max_right (1:ℝ) |x|).trans T)
  have J:Tendsto (fun R:ℝ=>x/R) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul x
  have V:=Complex.continuous_ofReal.continuousAt.tendsto.comp (H.tendsto.comp J)
  have D:=Complex.continuous_ofReal.continuousAt.tendsto.comp (scaled_deficit_limit x)
  have T:=V.mul ((D.const_add z).inv₀ (complex_ray_nonzero Z Z0 (show 0≤diffusionConstant*x^2 by positivity [diff_constant_pos])))
  unfold quadraticComplex
  apply T.congr'
  filter_upwards [U] with R W
  unfold complexResCore complexResMode;rw [if_pos W];rfl

theorem complex_res_core_integral{A:ℝ→ℝ}(M:Measurable A)(H:ContinuousAt A 0)
    {z:ℂ}(Z:z≠0)(Z0:0≤z.re){C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C):
    Tendsto (fun R:ℝ=>∫x:ℝ,complexResCore A z R x) atTop
      (𝓝 ((A 0:ℂ)*(∫x:ℝ,quadraticComplex z diffusionConstant x))):=by
  rw [←integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence
    (bound:=fun x:ℝ=>(C*complexCap z)/(1+(16/5)*x^2))
  · exact Eventually.of_forall (fun R=>(complex_res_core_meas M z R).aestronglyMeasurable)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
    exact ae_of_all _ (complex_res_core_bound Z Z0 C0 B P)
  · simpa only [div_eq_mul_inv] using (rational_period (d:=16/5) (by norm_num)).1.const_mul (C*complexCap z)
  · exact ae_of_all _ (complex_res_core_limit H Z Z0)

#print axioms complex_res_core_integral
end AdS5CFT4.Perturbative.Regge
