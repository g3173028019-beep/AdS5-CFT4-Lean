import AdS5CFT4.Perturbative.O6FourierWeight

/-! Genuine inverse Fourier identity with the original positive-axis
Eq.68 cosine measure, including the 2/π² Jacobian. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set MeasureTheory Filter
open scoped FourierTransform
open AdS4CFT3.MellinContactDoubleFourier (phase formula)
set_option backward.isDefEq.respectTransparency false

def spectralPhase(u ξ:ℝ):ℂ:=phase ξ u*spectral ξ

theorem spectralPhase_L1(u:ℝ):Integrable (spectralPhase u):=by
  refine spectral_L1.bdd_mul (c:=1) (by unfold phase;fun_prop) ?_
  exact ae_of_all _ (fun ξ=>by unfold phase;rw [Complex.norm_exp_ofReal_mul_I])

theorem spectralPhase_real(u ξ:ℝ):(spectralPhase u ξ).re=
    cos (2*π*ξ*u)*weight (π^2*|ξ|):=by
  unfold spectralPhase phase spectral
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.exp_ofReal_mul_I_re]
  rw [show -2*π*ξ*u= -(2*π*ξ*u) by ring,cos_neg]

theorem spectralPhase_real_even(u ξ:ℝ):(spectralPhase u (-ξ)).re=(spectralPhase u ξ).re:=by
  rw [spectralPhase_real,spectralPhase_real,abs_neg,show 2*π*(-ξ)*u= -(2*π*ξ*u) by ring,cos_neg]

theorem physical_kernel_inverse(u:ℝ):(𝓕 spectral u).re=kernel u:=by
  rw [formula]
  change (∫ξ:ℝ,spectralPhase u ξ).re=_
  have R:(∫ξ:ℝ,(spectralPhase u ξ).re)=(∫ξ:ℝ,spectralPhase u ξ).re:=integral_re (spectralPhase_L1 u)
  rw [←R]
  let f:ℝ→ℝ:=fun ξ=>(spectralPhase u ξ).re
  change (∫ξ:ℝ,f ξ)=_
  have F:Integrable f:=(spectralPhase_L1 u).re
  have E:(∫ξ in Iic (0:ℝ),f ξ)=∫ξ in Ioi 0,f ξ:=by
    have H:∀ξ:ℝ,f (-ξ)=f ξ:=spectralPhase_real_even u
    simpa only [H,neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  rw [←intervalIntegral.integral_Iic_add_Ioi (b:=0) F.integrableOn F.integrableOn,E,←two_mul]
  let h:ℝ→ℝ:=fun t=>cos (2*u*t/π)*weight t
  have S:(∫ξ in Ioi (0:ℝ),f ξ)=∫ξ in Ioi 0,h (π^2*ξ):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro ξ P
    unfold f h
    rw [spectralPhase_real,abs_of_pos P,show 2*π*ξ*u=2*u*(π^2*ξ)/π by
      field_simp [pi_ne_zero] <;>ring]
  rw [S,integral_comp_mul_left_Ioi h 0 (sq_pos_of_ne_zero pi_ne_zero),mul_zero,smul_eq_mul]
  unfold kernel h
  ring

#print axioms physical_kernel_inverse
end AdS5CFT4.Perturbative.O6Dilute
