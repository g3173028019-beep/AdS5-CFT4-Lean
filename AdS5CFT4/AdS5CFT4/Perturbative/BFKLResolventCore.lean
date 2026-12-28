import AdS5CFT4.Perturbative.BFKLDiffusionPhysical
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Actual real intercept resolvent, not analytic continuation
across the cut. The same measured BFKL deficit controls the
small-positive separation from the maximal j eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter MeasureTheory Set
open scoped Topology

def resCore(A:ℝ→ℝ)(R x:ℝ):ℝ:=
  if |x/R|≤1 then A (x/R)/(1+R^2*spectralDeficit (x/R)) else 0

theorem res_core_meas {A:ℝ→ℝ}(M:Measurable A)(R:ℝ):Measurable (resCore A R):=by
  unfold resCore
  apply Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_id.div_const R)) measurable_const)
  · exact (M.comp (measurable_id.div_const R)).div
      (measurable_const.add (measurable_const.mul (spectral_deficit_meas.comp (measurable_id.div_const R))))
  · exact measurable_const

theorem res_core_bound {A:ℝ→ℝ}{C:ℝ}(C0:0≤C)(H:∀ν,|A ν|≤C){R:ℝ}(P:0<R)(x:ℝ):
    |resCore A R x|≤C/(1+(16/5)*x^2):=by
  unfold resCore
  have E:0<1+R^2*spectralDeficit (x/R):=by positivity [deficit_nonneg (x/R)]
  split_ifs with W
  · rw [abs_div,abs_of_pos E]
    have J:=mul_le_mul_of_nonneg_left (deficit_inner _ W) (sq_nonneg R)
    rw [show R^2*(16/5*(x/R)^2)=16/5*x^2 by field_simp [P.ne'] <;> ring] at J
    exact div_le_div₀ C0 (H _) (by positivity) (by linarith)
  · simp only [abs_zero];positivity

theorem res_core_limit {A:ℝ→ℝ}(H:ContinuousAt A 0)(x:ℝ):
    Tendsto (fun R:ℝ=>resCore A R x) atTop (𝓝 (A 0/(1+diffusionConstant*x^2))):=by
  have U:∀ᶠ R:ℝ in atTop,|x/R|≤1:=by
    filter_upwards [eventually_ge_atTop (max 1 |x|)] with R T
    have P:0<R:=lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans T)
    rw [abs_div,abs_of_pos P]
    exact (div_le_iff₀ P).mpr (by simpa using (le_max_right (1:ℝ) |x|).trans T)
  have J:Tendsto (fun R:ℝ=>x/R) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul x
  have L:=(H.tendsto.comp J).div ((scaled_deficit_limit x).const_add 1)
    (show 1+diffusionConstant*x^2≠0 by positivity [diff_constant_pos])
  have E:(fun R:ℝ=>A (x/R)/(1+R^2*spectralDeficit (x/R)))=ᶠ[atTop]
      (fun R=>resCore A R x):=by
    filter_upwards [U] with R T
    unfold resCore
    rw [if_pos T]
  exact L.congr' E

theorem rational_period {d:ℝ}(D:0<d):
    Integrable (fun x:ℝ=>(1+d*x^2)⁻¹) ∧ (∫x:ℝ,(1+d*x^2)⁻¹)=π/sqrt d:=by
  have E:(fun x:ℝ=>(1+d*x^2)⁻¹)=(fun x=> (1+(sqrt d*x)^2)⁻¹):=by
    funext x
    rw [mul_pow,sq_sqrt D.le]
  rw [E]
  exact ⟨integrable_inv_one_add_mul_sq (sqrt_pos.mpr D).ne',by
    rw [integral_univ_inv_one_add_mul_sq,abs_of_pos (sqrt_pos.mpr D)]⟩

theorem res_core_integral {A:ℝ→ℝ}(M:Measurable A)(H:ContinuousAt A 0){C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C):
    Tendsto (fun R:ℝ=>∫x:ℝ,resCore A R x) atTop (𝓝 (A 0*(π/sqrt diffusionConstant))):=by
  have E:(∫x:ℝ,A 0/(1+diffusionConstant*x^2))=A 0*(π/sqrt diffusionConstant):=by
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul,(rational_period diff_constant_pos).2]
    ring
  rw [←E]
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun x:ℝ=>C/(1+(16/5)*x^2))
  · exact Eventually.of_forall (fun R=>(res_core_meas M R).aestronglyMeasurable)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
    exact ae_of_all _ (fun x=>by rw [Real.norm_eq_abs];exact res_core_bound C0 B P x)
  · simpa only [div_eq_mul_inv] using (rational_period (d:=16/5) (by norm_num)).1.const_mul C
  · exact ae_of_all _ (res_core_limit H)

#print axioms res_core_bound
#print axioms res_core_integral
end AdS5CFT4.Perturbative.Regge
