import AdS5CFT4.Perturbative.AdjointReggeModeEuler

/-! Restore the original complex angular harmonic, rather than just
its real cosine projection: the imaginary sine part of the actual
literal logarithmic profile vanishes by reflection of the measured
2π circle. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real Complex MeasureTheory
open scoped ComplexConjugate Interval

def profile(x θ:ℝ):ℝ:=literalProduct (point (Real.exp (-x)) θ)
def angleRead(n:ℤ)(x:ℝ):ℝ:=avg (fun θ=>cw n θ*profile x θ)
def complexPhase(n:ℤ)(θ:ℝ):ℂ:=Complex.exp ((((n:ℝ)*θ:ℝ):ℂ)*I)
def complexAngle(n:ℤ)(x:ℝ):ℂ:=
    (1/(2*π):ℝ) • (∫θ,complexPhase n θ*(profile x θ:ℂ) ∂circleMeasure)

theorem point_reflect(r θ:ℝ):point r (2*π-θ)=conj (point r θ):=by
  unfold point
  rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  have E:(((2*π-θ:ℝ):ℂ)*I)=2*(π:ℂ)*I+((θ:ℂ)*(-I)):=by push_cast;ring
  rw [E,Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]

theorem profile_reflect(x θ:ℝ):profile x (2*π-θ)=profile x θ:=by
  unfold profile;rw [point_reflect,literal_conj]

theorem profile_cont {x:ℝ}(X:x≠0):Continuous (profile x):=by
  have E:profile x=logProduct |x|:=funext (actual_literal_fold X)
  rw [E]
  unfold logProduct innerProfile
  have C:=diskLog_cont (exp_pos (-|x|)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr X)))
  exact C.mul (C.add continuous_const)

theorem actual_sine_angle(n:ℤ)(x:ℝ):
    (∫θ,Real.sin ((n:ℝ)*θ)*profile x θ ∂circleMeasure)=0:=by
  let f:ℝ→ℝ:=fun θ=>Real.sin ((n:ℝ)*θ)*profile x θ
  have E:(fun θ=>f (2*π-θ))=fun θ=> -f θ:=by
    funext θ;unfold f
    rw [profile_reflect,show (n:ℝ)*(2*π-θ)=(n:ℝ)*(2*π)-(n:ℝ)*θ by ring,
      Real.sin_int_mul_two_pi_sub,neg_mul]
  have H:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=2*π) f (2*π)
  simp only [sub_self,sub_zero] at H
  rw [E,intervalIntegral.integral_neg] at H
  unfold circleMeasure
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  change (∫θ in (0:ℝ)..(2*π),f θ)=0
  linarith

theorem actual_complexAngle {x:ℝ}(X:x≠0)(n:ℤ):
    complexAngle n x=(angleRead n x:ℂ):=by
  let f:ℝ→ℂ:=fun θ=>complexPhase n θ*(profile x θ:ℂ)
  have C:Continuous f:=
    (show Continuous (complexPhase n) by unfold complexPhase;fun_prop).mul
      (Complex.continuous_ofReal.comp (profile_cont X))
  have H:Integrable f circleMeasure:=(C.intervalIntegrable 0 (2*π)).1
  have R(θ:ℝ):(f θ).re=cw n θ*profile x θ:=by
    unfold f complexPhase cw
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
    ring
  have M(θ:ℝ):(f θ).im=Real.sin ((n:ℝ)*θ)*profile x θ:=by
    unfold f complexPhase
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_im]
    ring
  have R₁:(∫θ,(f θ).re ∂circleMeasure)=(∫θ,f θ∂circleMeasure).re:=integral_re H
  have M₁:(∫θ,(f θ).im ∂circleMeasure)=(∫θ,f θ∂circleMeasure).im:=integral_im H
  simp_rw [R] at R₁
  simp_rw [M] at M₁
  rw [actual_sine_angle] at M₁
  apply Complex.ext
  · unfold complexAngle angleRead avg
    change ((1/(2*π):ℝ) • (∫θ,f θ∂circleMeasure)).re=_
    rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,←R₁]
    simp
  · unfold complexAngle
    change ((1/(2*π):ℝ) • (∫θ,f θ∂circleMeasure)).im=_
    rw [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,←M₁]
    simp

#print axioms actual_sine_angle
#print axioms actual_complexAngle
end AdS5CFT4.Perturbative.AdjointRegge
