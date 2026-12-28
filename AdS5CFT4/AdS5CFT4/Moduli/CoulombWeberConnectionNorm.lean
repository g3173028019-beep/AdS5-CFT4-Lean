import AdS5CFT4.Moduli.CoulombWeberConnection
/-! Exact independent gamma modulus check of the Bogoliubov
normalization, after the source coefficient identification. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWeber
open Real Complex

theorem actual_gamma_coefficient_norm(x:ℝ)(g:ℂ)(G:normSq g=Real.pi/Real.cosh x):
    normSq ((Real.sqrt (2*Real.pi):ℂ)/g*
      Complex.exp (((-x/2:ℝ):ℂ)+Complex.I*((Real.pi/4:ℝ):ℂ)))=1+Real.exp (-2*x):=by
  have cp:=Real.cosh_pos x
  have E:normSq (Complex.exp (((-x/2:ℝ):ℂ)+Complex.I*((Real.pi/4:ℝ):ℂ)))=Real.exp (-x):=by
    rw [←Complex.sq_norm,Complex.norm_exp]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    rw [pow_two,←Real.exp_add,show -x/2+-x/2= -x by ring]
  rw [Complex.normSq_mul,Complex.normSq_div,G,Complex.normSq_ofReal,←pow_two,Real.sq_sqrt (by positivity:0≤2*Real.pi),E]
  have H:2*Real.pi/(Real.pi/Real.cosh x)=2*Real.cosh x:=by field_simp [Real.pi_ne_zero,cp.ne']
  rw [H,show -2*x= -x+-x by ring,Real.exp_add,Real.cosh_eq]
  have T:Real.exp x*Real.exp (-x)=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  nlinarith

theorem alpha_normSq(v m2:ℝ):
    Complex.normSq (alpha v m2)=1+Complex.normSq (beta v m2):=by
  rw [beta_normSq]
  unfold alpha
  have H:=actual_gamma_coefficient_norm (Real.pi*kappa v m2) (Complex.Gamma (1/2-par v m2)) (gamma_half_norm (kappa v m2))
  rw [show -Real.pi*kappa v m2/2= -(Real.pi*kappa v m2)/2 by ring,
    show -2*Real.pi*kappa v m2= -2*(Real.pi*kappa v m2) by ring]
  exact H

#print axioms actual_gamma_coefficient_norm
#print axioms alpha_normSq
end AdS5CFT4.Moduli.CoulombWeber
