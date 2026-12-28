import AdS5CFT4.Localization.InternalCuspSmallAngleMeasured
import Mathlib.Topology.Order.IntermediateValue
/-! The actual measured angle parametrizes a genuine neighborhood of
zero, rather than a one-way formal curve. Pointwise monotonicity and
a radial-integrable Lipschitz bound on 0≤ℓ≤ 1/2 yield strict
bijectivity onto the small-angle interval. -/
noncomputable section
open Real Set MeasureTheory
namespace AdS5CFT4.Localization.InternalCusp

lemma saddle_s_bounds(ℓ ρ:ℝ)(L:0 ≤ ℓ)(U:ℓ ≤ 1/2):
    1/2 ≤ sArg ℓ ρ ∧ sArg ℓ ρ ≤ 1:=
  sqrt_bounds_quarter (tArg ℓ ρ) (tArg_bound ℓ ρ).1 (small_arg ℓ ρ L U)

lemma rate_diff_bounds(a b ρ:ℝ)(A:0 ≤ a)(B:a ≤ b)(C:b ≤ 1/2):
    (b-a)*sechR ρ ≤ rate b ρ-rate a ρ ∧
    rate b ρ-rate a ρ ≤ 4*(b-a)*sechR ρ:=by
  let h:=sechR ρ
  let s:=sArg a ρ
  let t:=sArg b ρ
  have A1:a ≤ 1/2:=B.trans C
  have B0:0 ≤ b:=A.trans B
  have H:0 ≤ h:=(sech_pos ρ).le
  have H1:h ≤ 1:=sech_le_one ρ
  have S:=saddle_s_bounds a ρ A A1
  have T:=saddle_s_bounds b ρ B0 C
  change 1/2 ≤ s ∧ s ≤ 1 at S
  change 1/2 ≤ t ∧ t ≤ 1 at T
  have S0:0 < s:=by linarith [S.1]
  have T0:0 < t:=by linarith [T.1]
  have E:s^2-t^2=(b^2-a^2)*h^2:=by
    change (sArg a ρ)^2-(sArg b ρ)^2=_
    rw [sArg_sq (small_domain A A1),sArg_sq (small_domain B0 C)]
    unfold tArg h
    ring
  have D:0 ≤ b-a:=sub_nonneg.mpr B
  have P:0 ≤ b^2-a^2:=sub_nonneg.mpr (pow_le_pow_left₀ A B 2)
  have Q:b^2-a^2 ≤ b-a:=by nlinarith [mul_nonneg D (show 0 ≤ 1-b-a by linarith)]
  have HH:h^2 ≤ 1:=by nlinarith
  have K:0 ≤ s^2-t^2:=by rw [E];positivity
  have J:s^2-t^2 ≤ b-a:=by
    rw [E]
    exact (mul_le_mul_of_nonneg_left HH P).trans (by simpa using Q)
  have ST:t ≤ s:=by
    by_contra! L
    exact (not_lt_of_ge K) (sub_neg.mpr (pow_lt_pow_left₀ L S0.le (by norm_num : 2≠0)))
  have R:s-t≤ b-a:=by
    have F:1 ≤ s+t:=by linarith [S.1,T.1]
    have G:=mul_le_mul_of_nonneg_left F (sub_nonneg.mpr ST)
    linarith only [G,J]
  have I:0 ≤ 1/t-1/s:=sub_nonneg.mpr (one_div_le_one_div_of_le T0 ST)
  have U:1/t-1/s≤ 4*(b-a):=by
    rw [show 1/t-1/s=(s-t)/(s*t) by field_simp [S0.ne',T0.ne'] <;>ring]
    apply (div_le_iff₀ (mul_pos S0 T0)).2
    have F:(1:ℝ)/4 ≤ s*t:=by nlinarith [mul_nonneg (sub_nonneg.mpr S.1) (sub_nonneg.mpr T.1)]
    have G:=mul_le_mul_of_nonneg_left F (show 0 ≤ 4*(b-a) by positivity)
    linarith only [G,R]
  have V1:1 ≤ 1/t:=(le_div_iff₀ T0).2 (by simpa using T.2)
  have V2:1/t ≤ 2:=(div_le_iff₀ T0).2 (by linarith [T.1])
  have X:rate b ρ-rate a ρ=h*((b-a)*(1/t)+a*(1/t-1/s)):=by
    rw [rate_factor b ρ (small_domain B0 C),rate_factor a ρ (small_domain A A1)]
    change b*h*(1/t)-a*h*(1/s)=_
    ring
  rw [X]
  have L1:=mul_le_mul_of_nonneg_left V1 D
  have L2:=mul_nonneg A I
  have R1:=mul_le_mul_of_nonneg_left V2 D
  have R2:=mul_le_mul_of_nonneg_left U A
  have R3:=mul_le_mul_of_nonneg_right A1 (show 0 ≤ 4*(b-a) by positivity)
  constructor
  · have Z:b-a≤(b-a)*(1/t)+a*(1/t-1/s):=by linarith only [L1,L2]
    have K:=mul_le_mul_of_nonneg_left Z H
    linarith only [K]
  · have Z:(b-a)*(1/t)+a*(1/t-1/s)≤ 4*(b-a):=by linarith only [R1,R2,R3]
    have L:=mul_le_mul_of_nonneg_left Z H
    linarith only [L]

lemma angle_diff_bounds(a b:ℝ)(A:0 ≤ a)(B:a ≤ b)(C:b ≤ 1/2):
    π*(b-a) ≤ angle b-angle a ∧ angle b-angle a ≤ 4*π*(b-a):=by
  have I:=actual_rate_L1 (small_domain A (B.trans C))
  have J:=actual_rate_L1 (small_domain (A.trans B) C)
  have L:=integral_mono (sech_L1.const_mul (b-a)) (J.sub I)
    (fun ρ=>(rate_diff_bounds a b ρ A B C).1)
  have R:=integral_mono (J.sub I) (sech_L1.const_mul (4*(b-a)))
    (fun ρ=>(rate_diff_bounds a b ρ A B C).2)
  simp only [Pi.sub_apply] at L R
  rw [integral_const_mul,exact_sech_mass,integral_sub J I] at L
  rw [integral_sub J I,integral_const_mul,exact_sech_mass] at R
  unfold angle
  exact ⟨by linarith only [L],by linarith only [R]⟩

theorem actual_angle_strictMono:StrictMonoOn angle (Icc 0 (1/2)):=by
  intro a A b B H
  have J:0 < π*(b-a):=mul_pos pi_pos (sub_pos.mpr H)
  have L:π*(b-a) ≤ angle b-angle a:=(angle_diff_bounds a b A.1 H.le B.2).1
  linarith only [J,L]

theorem actual_angle_lipschitz(a b:ℝ)(A:a∈Icc 0 (1/2))(B:b∈Icc 0 (1/2)):
    |angle a-angle b| ≤ 4*π*|a-b|:=by
  wlog H:a ≤ b generalizing a b
  · simpa only [abs_sub_comm] using this b a B A (le_of_not_ge H)
  have L:=angle_diff_bounds a b A.1 H B.2
  have K:0 ≤ angle b-angle a:=(mul_nonneg pi_pos.le (sub_nonneg.mpr H)).trans L.1
  rw [abs_sub_comm (angle a) (angle b),abs_sub_comm a b,abs_of_nonneg K,abs_of_nonneg (sub_nonneg.mpr H)]
  exact L.2

theorem actual_angle_continuousOn:ContinuousOn angle (Icc 0 (1/2)):=by
  rw [Metric.continuousOn_iff]
  intro b B ε E
  have P:0 < 4*π:=by positivity
  refine ⟨ε/(4*π),div_pos E P,?_⟩
  intro a A H
  rw [Real.dist_eq] at H ⊢
  have K:=actual_angle_lipschitz a b A B
  have J:|a-b| *(4*π) < ε:=(lt_div_iff₀ P).1 H
  linarith only [J,K]

lemma angle_zero:angle 0=0:=by simp [angle,rate]
theorem actual_small_angle_exists_unique(θ:ℝ)(H:0 ≤ θ)(U:θ ≤ angle (1/2)):
    ∃! ℓ:ℝ,ℓ∈Icc 0 (1/2) ∧ angle ℓ=θ:=by
  have W:θ∈Icc (angle 0) (angle (1/2)):=by rw [angle_zero];exact ⟨H,U⟩
  obtain ⟨ℓ,L,E⟩:=intermediate_value_Icc (by norm_num : (0:ℝ)≤ 1/2) actual_angle_continuousOn W
  refine ⟨ℓ,⟨L,E⟩,?_⟩
  intro a A
  exact actual_angle_strictMono.injOn A.1 L (A.2.trans E.symm)

#print axioms actual_angle_strictMono
#print axioms actual_small_angle_exists_unique
end AdS5CFT4.Localization.InternalCusp
