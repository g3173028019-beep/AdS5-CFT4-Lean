import AdS5CFT4.Localization.InternalCuspSaddleMeasure
import AdS5CFT4.Localization.InternalCuspBinomialControl
/-! The actual unbounded radial integrands have uniform angle and
quartic action remainders bounded by the integrable sech density.
No termwise expansion under an unverified world-sheet integral. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.InternalCusp

lemma small_arg(ℓ ρ:ℝ)(L:0 ≤ ℓ)(U:ℓ ≤ 1/2):tArg ℓ ρ ≤ 1/4:=by
  have T:ℓ^2 ≤ 1/4:=by nlinarith
  exact (tArg_bound ℓ ρ).2.trans T

lemma small_domain{ℓ:ℝ}(L:0 ≤ ℓ)(U:ℓ ≤ 1/2):|ℓ| < 1:=by
  rw [abs_of_nonneg L]
  linarith

lemma actual_rate_expand(ℓ ρ:ℝ)(L:0 ≤ ℓ)(U:ℓ ≤ 1/2):
    ℓ*sechR ρ+ℓ^3/2*sechR ρ^3 ≤ rate ℓ ρ ∧
    rate ℓ ρ ≤ ℓ*sechR ρ+ℓ^3/2*sechR ρ^3+3*ℓ^5*sechR ρ:=by
  have H:=small_domain L U
  let s:=sechR ρ
  let t:=tArg ℓ ρ
  have S:0 ≤ s:=(sech_pos ρ).le
  have T:0 ≤ t:=(tArg_bound ℓ ρ).1
  have D:=binomial_linear t T (small_arg ℓ ρ L U)
  change 0 ≤ invS ℓ ρ-1-t/2 ∧ invS ℓ ρ-1-t/2 ≤ 3*t^2 at D
  have A:=mul_nonneg (mul_nonneg L S) D.1
  have B:=mul_le_mul_of_nonneg_left D.2 (mul_nonneg L S)
  have C:s^5 ≤ s:=sech_power_le ρ 5 (by norm_num)
  have E:=mul_le_mul_of_nonneg_left C (show 0 ≤ 3*ℓ^5 by positivity)
  rw [rate_factor ℓ ρ H]
  change ℓ*s+ℓ^3/2*s^3 ≤ ℓ*s*invS ℓ ρ ∧ ℓ*s*invS ℓ ρ ≤ ℓ*s+ℓ^3/2*s^3+3*ℓ^5*s
  change 0 ≤ ℓ*s*(invS ℓ ρ-1-(ℓ^2*s^2)/2) at A
  change ℓ*s*(invS ℓ ρ-1-(ℓ^2*s^2)/2) ≤ ℓ*s*(3*(ℓ^2*s^2)^2) at B
  constructor <;>linarith only [A,B,E]

lemma cosh_arg_one(ℓ ρ:ℝ):cosh ρ*tArg ℓ ρ=ℓ^2*sechR ρ:=by
  unfold tArg sechR
  field_simp [(cosh_pos ρ).ne']
lemma cosh_arg_two(ℓ ρ:ℝ):cosh ρ*(tArg ℓ ρ)^2=ℓ^4*sechR ρ^3:=by
  unfold tArg sechR
  field_simp [(cosh_pos ρ).ne']
  <;>ring
lemma cosh_arg_three(ℓ ρ:ℝ):cosh ρ*(tArg ℓ ρ)^3=ℓ^6*sechR ρ^5:=by
  unfold tArg sechR
  field_simp [(cosh_pos ρ).ne']
  <;>ring

lemma actual_energy_expand(ℓ ρ:ℝ)(L:0 ≤ ℓ)(U:ℓ ≤ 1/2):
    ℓ^2/2*sechR ρ+3*ℓ^4/8*sechR ρ^3 ≤ renorm ρ (rate ℓ ρ) ∧
    renorm ρ (rate ℓ ρ) ≤ ℓ^2/2*sechR ρ+3*ℓ^4/8*sechR ρ^3+5*ℓ^6*sechR ρ:=by
  have H:=small_domain L U
  let t:=tArg ℓ ρ
  have T:0 ≤ t:=(tArg_bound ℓ ρ).1
  have D:=binomial_quadratic t T (small_arg ℓ ρ L U)
  change 0 ≤ invS ℓ ρ-1-t/2-3*t^2/8 ∧ invS ℓ ρ-1-t/2-3*t^2/8 ≤ 5*t^3 at D
  have A:=mul_nonneg (cosh_pos ρ).le D.1
  have B:=mul_le_mul_of_nonneg_left D.2 (cosh_pos ρ).le
  have C:sechR ρ^5 ≤ sechR ρ:=sech_power_le ρ 5 (by norm_num)
  have E:=mul_le_mul_of_nonneg_left C (show 0 ≤ 5*ℓ^6 by positivity)
  have J:cosh ρ*(invS ℓ ρ-1-t/2-3*t^2/8)=renorm ρ (rate ℓ ρ)-
    (cosh ρ*t)/2-3*(cosh ρ*t^2)/8:=by
    rw [actual_renorm_factor ℓ ρ H]
    ring
  rw [J] at A B
  rw [show cosh ρ*(5*t^3)=5*(cosh ρ*t^3) by ring] at B
  -- explicit product identities, retaining true powers under the radial integral
  change 0 ≤ renorm ρ (rate ℓ ρ)-(cosh ρ*tArg ℓ ρ)/2-3*(cosh ρ*(tArg ℓ ρ)^2)/8 at A
  change renorm ρ (rate ℓ ρ)-(cosh ρ*tArg ℓ ρ)/2-3*(cosh ρ*(tArg ℓ ρ)^2)/8 ≤
    5*(cosh ρ*(tArg ℓ ρ)^3) at B
  rw [cosh_arg_one,cosh_arg_two] at A B
  rw [cosh_arg_three] at B
  constructor <;>linarith only [A,B,E]

#print axioms actual_rate_expand
#print axioms actual_energy_expand
end AdS5CFT4.Localization.InternalCusp
