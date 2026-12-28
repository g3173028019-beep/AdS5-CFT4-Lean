import AdS5CFT4.Perturbative.BDSBareSourceDensity
import AdS5CFT4.Perturbative.XXXHalfFilledLieb
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Actual undressed finite-g half-filled BDS continuum equation.
The positive candidate solves the true averaged bare source equation
because translation averaging commutes with convolution. The input
is the no-hole continuum equation, not finite-chain root convergence;
BES dressing is not included. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BDSBare
open Real MeasureTheory Set Filter

def cauchyTwo (u:ℝ):ℝ:=1/(π*(1+u^2))
def convR (k f:ℝ→ℝ)(u:ℝ):ℝ:=∫v:ℝ,k v*f (u-v)

theorem cauchyTwo_cont:Continuous cauchyTwo:=by
  unfold cauchyTwo;fun_prop (disch:=intro x;positivity)

theorem cauchyTwo_L1:Integrable cauchyTwo:=by
  have A:=integrable_inv_one_add_sq.const_mul π⁻¹
  refine A.congr (ae_of_all _ (fun x=>?_))
  unfold cauchyTwo;rw [one_div,mul_inv_rev,mul_comm]

theorem profile_bound(t:ℝ):‖halfProfile t‖ ≤ 1/2:=by
  unfold halfProfile
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have C:1≤cosh (π*t):=Real.one_le_cosh _
  exact (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)).mpr (by linarith)

theorem conv_average_integrable(g u:ℝ):
    Integrable (fun z:ℝ×ℝ=>cauchyTwo z.1*halfProfile (u-z.1-shift g z.2))
      (volume.prod circleMeasure):=by
  have C:Continuous (fun z:ℝ×ℝ=>cauchyTwo z.1*halfProfile (u-z.1-shift g z.2)):=by
    exact (cauchyTwo_cont.comp continuous_fst).mul (halfProfile_cont.comp (by unfold shift;fun_prop))
  have A:Integrable (fun z:ℝ×ℝ=>‖cauchyTwo z.1‖*(1/2)) (volume.prod circleMeasure):=
    ((cauchyTwo_L1.norm.comp_fst circleMeasure).mul_const _)
  refine A.mono' C.aestronglyMeasurable (ae_of_all _ (fun z=>?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (profile_bound _) (norm_nonneg _)

theorem actual_commutation(g u:ℝ):
    convR cauchyTwo (bareDensity g) u=average g (convR cauchyTwo halfProfile) u:=by
  let F:=fun v θ:ℝ=>cauchyTwo v*halfProfile (u-v-shift g θ)
  have A:Integrable (Function.uncurry F) (volume.prod circleMeasure):=conv_average_integrable g u
  have FS:(∫v:ℝ,∫θ,F v θ ∂circleMeasure)=(∫θ,∫v:ℝ,F v θ ∂volume ∂circleMeasure):=
    integral_integral_swap A
  unfold convR bareDensity average
  calc
    _=(2*π)⁻¹*∫v:ℝ,∫θ,F v θ ∂circleMeasure:=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun v=>by
        change cauchyTwo v*((2*π)⁻¹*∫θ,halfProfile (u-v-shift g θ) ∂circleMeasure)=
          (2*π)⁻¹*∫θ,cauchyTwo v*halfProfile (u-v-shift g θ) ∂circleMeasure
        rw [integral_const_mul];ring)
    _=(2*π)⁻¹*∫θ,∫v:ℝ,F v θ ∂volume ∂circleMeasure:=by rw [FS]
    _=_:=by
      have H:(fun θ=>∫ v:ℝ,F v θ)=(fun θ=>∫ v:ℝ,cauchyTwo v*halfProfile (u-shift g θ-v)):=by
        funext θ
        simp only [F,sub_right_comm u _ (shift g θ)]
      rw [H]

theorem sourceOne_cont:Continuous cauchyOne:=by unfold cauchyOne;fun_prop (disch:=intro x;positivity)

theorem base_lieb_real(u:ℝ):
    halfProfile u+convR cauchyTwo halfProfile u=cauchyOne u:=by
  have E:=congrFun XXX.HalfFilled.root_solves u
  change XXX.HalfFilled.rootDensity u+XXX.HalfFilled.conv 1 XXX.HalfFilled.rootDensity u=XXX.HalfFilled.cauchy (1/2) u at E
  rw [XXX.HalfFilled.conv_read] at E
  have W:(∫t:ℝ,XXX.HalfFilled.cauchy 1 t*XXX.HalfFilled.rootDensity (u-t))=
      ((convR cauchyTwo halfProfile u:ℝ):ℂ):=by
    unfold convR
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ (fun t=>by unfold XXX.HalfFilled.cauchy XXX.HalfFilled.rootDensity cauchyTwo halfProfile;push_cast;ring)
  rw [W] at E
  unfold XXX.HalfFilled.rootDensity XXX.HalfFilled.cauchy at E
  have F:((((1/2:ℝ)/(π*((1/2)^2+u^2)):ℝ):ℂ)=(cauchyOne u:ℂ)):=by
    unfold cauchyOne
    push_cast
    field_simp [pi_ne_zero]
    <;>ring
  rw [F] at E
  change (halfProfile u:ℂ)+(convR cauchyTwo halfProfile u:ℂ)=(cauchyOne u:ℂ) at E
  exact_mod_cast E

theorem actual_bare_lieb(g u:ℝ):
    bareDensity g u+convR cauchyTwo (bareDensity g) u=bareSource g u:=by
  rw [actual_commutation,show convR cauchyTwo halfProfile=(fun u=>cauchyOne u-halfProfile u) by
    funext u;linarith [base_lieb_real u]]
  unfold bareDensity bareSource average
  have A:Integrable (fun θ=>cauchyOne (u-shift g θ)) circleMeasure:=
    ((sourceOne_cont.comp (by unfold shift;fun_prop)).intervalIntegrable _ _).1
  have B:Integrable (fun θ=>halfProfile (u-shift g θ)) circleMeasure:=
    ((halfProfile_cont.comp (by unfold shift;fun_prop)).intervalIntegrable _ _).1
  rw [integral_sub A B]
  ring

#print axioms actual_commutation
#print axioms actual_bare_lieb
end AdS5CFT4.Perturbative.BDSBare
