import AdS5CFT4.Perturbative.BESHLSemicircle
import AdS5CFT4.Perturbative.BESHLPlancherel
import AdS5CFT4.Perturbative.BESHLIntegration

/-! The selected Hernández–López coefficient from the
original BES c₂₃ integral. Independently measured compact
semicircle L² norm and the actual Bessel Fourier transform
give its exact squared period by genuine Plancherel and
real rescaling. Combine with the bounded-thermal-derivative
identity, without any assumed HL coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set MeasureTheory Filter FourierTransform
open scoped Topology

theorem semi_fourier_sq(y:ℝ):‖𝓕 semicircle y‖^2=(π/2)^2*j1Sq (π*y):=by
  rw [actual_semicircle_fourier,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
  rfl

theorem semicircle_memLp:MemLp semicircle 2:=by
  apply (memLp_two_iff_integrable_sq_norm semicircle_cont.aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  rw [semicircle_sq_integral]
  norm_num

theorem semi_fourier_memLp:MemLp (𝓕 semicircle) 2:=by
  have C:Continuous (𝓕 semicircle):=by
    have H:(𝓕 semicircle)=(fun y:ℝ=>((π/2*j1Scaled (π*y):ℝ):ℂ)):=funext actual_semicircle_fourier
    rw [H]
    exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_j1.comp (continuous_const.mul continuous_id)))
  apply (memLp_two_iff_integrable_sq_norm C.aestronglyMeasurable).mpr
  have I:Integrable (fun y:ℝ=>j1Sq (π*y)):=
    j1Sq_L1.comp_mul_left' pi_ne_zero
  exact ((I.const_mul ((π/2)^2))).congr (ae_of_all _ (fun y=>(semi_fourier_sq y).symm))

theorem j1_full_period:(∫x:ℝ,j1Sq x)=16/(3*π):=by
  have H:=measured_plancherel semicircle_L1 semicircle_memLp semi_fourier_memLp
  simp_rw [semi_fourier_sq] at H
  rw [semicircle_sq_integral,integral_const_mul,Measure.integral_comp_mul_left j1Sq π] at H
  rw [abs_of_pos (inv_pos.mpr pi_pos),smul_eq_mul] at H
  have E:π/4*(∫x:ℝ,j1Sq x)=4/3:=by
    calc _=(π/2)^2*(π⁻¹*∫x:ℝ,j1Sq x):=by field_simp [pi_ne_zero] <;>ring
         _=_:=H
  apply (eq_div_iff (mul_ne_zero (by norm_num: (3:ℝ)≠0) pi_ne_zero)).mpr
  linear_combination 12*E

theorem j1_half_period:(∫x in Ioi (0:ℝ),j1Sq x)=8/(3*π):=by
  have H:=integral_comp_abs (f:=j1Sq)
  have E(x:ℝ):j1Sq |x|=j1Sq x:=by
    by_cases X:0 ≤ x
    · rw [abs_of_nonneg X]
    · rw [abs_of_nonpos (le_of_not_ge X),j1Sq_even]
  simp_rw [E] at H
  rw [j1_full_period] at H
  linear_combination -(1/2:ℝ)*H

theorem actual_HernandezLopez23:
    Tendsto (fun g:ℝ=>actualC23 g-g) atTop (𝓝 (-4/(3*π))):=by
  have H:=actual_subleading_limit
  rw [j1_half_period] at H
  rw [show -(1/2:ℝ)*(8/(3*π))= -4/(3*π) by ring] at H
  exact H

#print axioms j1_half_period
#print axioms actual_HernandezLopez23
end AdS5CFT4.Perturbative.BES
