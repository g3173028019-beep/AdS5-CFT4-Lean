import AdS5CFT4.Localization.InternalCuspSmallAngleKernel
/-! Actual radial integration of both small-internal-angle expansions
with explicit higher-order bounds. The measured coefficients follow
from the independently proved sech and cubic sech moments. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.InternalCusp

lemma integrate_two_moments(f:ℝ→ℝ)(I:Integrable f)(a b c:ℝ)
    (P:∀ x,a*sechR x+b*sechR x^3 ≤ f x)
    (Q:∀ x,f x ≤ a*sechR x+b*sechR x^3+c*sechR x):
    a*π+b*(π/2) ≤ (∫x,f x) ∧ (∫x,f x) ≤ a*π+b*(π/2)+c*π:=by
  have A:Integrable (fun x=>a*sechR x):=sech_L1.const_mul a
  have B:Integrable (fun x=>b*sechR x^3):=(sech_power_L1 3 (by norm_num)).const_mul b
  have C:Integrable (fun x=>c*sechR x):=sech_L1.const_mul c
  have L:=integral_mono (A.add B) I P
  have R:=integral_mono I ((A.add B).add C) Q
  have E1:=integral_add A B
  have E2:=integral_add (A.add B) C
  simp only [Pi.add_apply] at E1 E2 L R
  rw [E1,integral_const_mul,integral_const_mul,exact_sech_mass,exact_sech_cubic] at L
  rw [E2,E1,integral_const_mul,integral_const_mul,integral_const_mul,exact_sech_mass,exact_sech_cubic] at R
  exact ⟨L,R⟩

theorem actual_angle_remainder(ℓ:ℝ)(L:0 ≤ ℓ)(U:ℓ ≤ 1/2):
    0 ≤ angle ℓ-π*ℓ-π*ℓ^3/4 ∧ angle ℓ-π*ℓ-π*ℓ^3/4 ≤ 3*π*ℓ^5:=by
  have H:=integrate_two_moments (rate ℓ) (actual_rate_L1 (small_domain L U)) ℓ (ℓ^3/2) (3*ℓ^5)
    (fun x=>(actual_rate_expand ℓ x L U).1) (fun x=>(actual_rate_expand ℓ x L U).2)
  unfold angle
  constructor <;>linarith only [H.1,H.2]

theorem actual_action_remainder(ℓ:ℝ)(L:0 ≤ ℓ)(U:ℓ ≤ 1/2):
    0 ≤ reducedEnergy ℓ-π*ℓ^2/2-3*π*ℓ^4/16 ∧
      reducedEnergy ℓ-π*ℓ^2/2-3*π*ℓ^4/16 ≤ 5*π*ℓ^6:=by
  have H:=integrate_two_moments (fun ρ=>renorm ρ (rate ℓ ρ)) (actual_renorm_L1 (small_domain L U))
    (ℓ^2/2) (3*ℓ^4/8) (5*ℓ^6)
    (fun x=>(actual_energy_expand ℓ x L U).1) (fun x=>(actual_energy_expand ℓ x L U).2)
  unfold reducedEnergy
  constructor <;>linarith only [H.1,H.2]

#print axioms actual_angle_remainder
#print axioms actual_action_remainder
end AdS5CFT4.Localization.InternalCusp
