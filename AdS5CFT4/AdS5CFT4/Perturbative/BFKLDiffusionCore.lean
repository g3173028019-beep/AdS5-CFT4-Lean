import AdS5CFT4.Perturbative.BFKLDiffusionWindow

/-! Genuine scaled Fourier--Mellin Gaussian limit in the
forward n=0 LL spectral window. No input completeness of all
conformal-spin modes and no replacement by a Gaussian at
finite rapidity. An external absolutely integrable bounded
impact profile is kept explicit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter MeasureTheory Set
open scoped Topology

def scaledCore(A:ℝ→ℝ)(R b x:ℝ):ℝ:=
  if |x/R|≤1 then A (x/R)*exp (-R^2*spectralDeficit (x/R))*cos (b*x) else 0

theorem scaled_core_meas {A:ℝ→ℝ}(M:Measurable A)(R b:ℝ):Measurable (scaledCore A R b):=by
  unfold scaledCore
  apply Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_id.div_const R)) measurable_const)
  · exact ((M.comp (measurable_id.div_const R)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul (spectral_deficit_meas.comp (measurable_id.div_const R))))).mul
      ((continuous_cos.comp (continuous_const.mul continuous_id)).measurable)
  · exact measurable_const

theorem scaled_core_bound {A:ℝ→ℝ}{C:ℝ}(C0:0≤C)(H:∀ν,|A ν|≤C){R:ℝ}(P:0<R)(b x:ℝ):
    |scaledCore A R b x|≤C*exp (-(16/5)*x^2):=by
  unfold scaledCore
  split_ifs with U
  · rw [abs_mul,abs_mul,abs_of_nonneg (exp_pos _).le]
    have B:exp (-R^2*spectralDeficit (x/R))≤exp (-(16/5)*x^2):=by
      apply exp_le_exp.mpr
      have E:=mul_le_mul_of_nonneg_left (deficit_inner _ U) (sq_nonneg R)
      rw [show R^2*(16/5*(x/R)^2)=16/5*x^2 by field_simp [P.ne'] <;> ring] at E
      linarith
    calc _≤(C*exp (-(16/5)*x^2))*1:=
         mul_le_mul (mul_le_mul (H _) B (exp_pos _).le C0) (abs_cos_le_one _) (abs_nonneg _) (by positivity)
         _=_:=by ring
  · simp only [abs_zero];positivity

theorem scaled_core_limit {A:ℝ→ℝ}(H:ContinuousAt A 0)(b x:ℝ):
    Tendsto (fun R:ℝ=>scaledCore A R b x) atTop
      (𝓝 (A 0*exp (-diffusionConstant*x^2)*cos (b*x))):=by
  have U:∀ᶠ R:ℝ in atTop,|x/R|≤1:=by
    filter_upwards [eventually_ge_atTop (max 1 |x|)] with R T
    have P:0<R:=lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans T)
    rw [abs_div,abs_of_pos P]
    exact (div_le_iff₀ P).mpr (by simpa using (le_max_right (1:ℝ) |x|).trans T)
  have J:Tendsto (fun R:ℝ=>x/R) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul x
  have U0:Tendsto (fun R:ℝ=>exp (-(R^2*spectralDeficit (x/R)))) atTop (𝓝 (exp (-(diffusionConstant*x^2)))):=
    Real.continuous_exp.continuousAt.tendsto.comp (scaled_deficit_limit x).neg
  have L:=(H.tendsto.comp J).mul U0 |>.mul_const (cos (b*x))
  have E:(fun R:ℝ=>A (x/R)*exp (-(R^2*spectralDeficit (x/R)))*cos (b*x))=ᶠ[atTop]
      (fun R=>scaledCore A R b x):=by
    filter_upwards [U] with R T
    unfold scaledCore
    rw [if_pos T]
    ring
  simpa only [Function.comp_apply,neg_mul] using (L.congr' E)

theorem scaled_core_integral {A:ℝ→ℝ}(M:Measurable A)(H:ContinuousAt A 0){C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C)(b:ℝ):
    Tendsto (fun R:ℝ=>∫x:ℝ,scaledCore A R b x) atTop
      (𝓝 (∫x:ℝ,A 0*exp (-diffusionConstant*x^2)*cos (b*x))):=by
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun x:ℝ=>C*exp (-(16/5)*x^2))
  · exact Eventually.of_forall (fun R=>(scaled_core_meas M R b).aestronglyMeasurable)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
    exact ae_of_all _ (fun x=>by rw [Real.norm_eq_abs];exact scaled_core_bound C0 B P b x)
  · exact (integrable_exp_neg_mul_sq (by norm_num:0<(16/5:ℝ))).const_mul C
  · exact ae_of_all _ (scaled_core_limit H b)

#print axioms scaled_core_limit
#print axioms scaled_core_integral
end AdS5CFT4.Perturbative.Regge
