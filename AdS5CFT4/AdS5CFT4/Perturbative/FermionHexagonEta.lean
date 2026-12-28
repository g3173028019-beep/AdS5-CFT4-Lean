import AdS5CFT4.Perturbative.FermionHexagonSpinFrame

/-! Actual real-momentum physical η branch and smooth nonzero
normalization on each physical nonzero-g exterior chart. The
square is derived directly from the original massive Zhukovsky
shell, not selected independently of the excitation energy. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep

def fermionEta(g p:ℝ):ℂ:=phase (p/4)*(Real.sqrt ((1+energy g p)/(2*g)):ℂ)

theorem etaRadical(g p:ℝ)(G:0<g)(P:Real.sin (p/2)≠0):
    I*((invMinus g p)⁻¹-(invPlus g p)⁻¹)=((1+energy g p)/(2*g):ℝ):=by
  have A:= (amp_forms G.ne' P).2
  rw [mul_sub]
  change I*(((amplitude g p:ℝ):ℂ)*phase (p/2))⁻¹-I*(((amplitude g p:ℝ):ℂ)*phase (-(p/2)))⁻¹=_
  rw [mul_inv_rev,mul_inv_rev,phase_inv_flip,phase_inv_flip,neg_neg,←Complex.ofReal_inv,
    phase_components_real,phase_components_real,Real.sin_neg,Real.cos_neg]
  have E:(amplitude g p)⁻¹*Real.sin (p/2)=(energy g p+1)/(4*g):=by
    rw [A]
    field_simp [P,G.ne']
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,sub_zero]
    have H:(1+energy g p)/(2*g)=2*((amplitude g p)⁻¹*Real.sin (p/2)):=by
      rw [E]
      ring
    rw [H]
    ring
  · simp only [Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,sub_zero]
    ring

theorem actual_fermion_eta_square(g p:ℝ)(G:0<g)(P:Real.sin (p/2)≠0):
    fermionEta g p^2=phase (p/2)*I*((invMinus g p)⁻¹-(invPlus g p)⁻¹):=by
  unfold fermionEta
  rw [mul_pow,←Complex.ofReal_pow,Real.sq_sqrt (div_nonneg (by linarith [energy_pos g p]) (by positivity)),pow_two,←phase_add,
    show p/4+p/4=p/2 by ring,mul_assoc,etaRadical g p G P]

theorem fermionEta_nonzero(g p:ℝ)(G:0<g):fermionEta g p≠0:=by
  unfold fermionEta
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (div_pos (by linarith [energy_pos g p]) (by positivity))).ne')

theorem fermionEta_cont(g:ℝ):Continuous (fermionEta g):=by
  unfold fermionEta
  have A:Continuous (fun p=>phase (p/4)):=by unfold phase;fun_prop
  have B:Continuous (fun p=>energy g p):=by unfold energy;fun_prop
  have C:Continuous (fun p=>Real.sqrt ((1+energy g p)/(2*g))):=
    ((continuous_const.add B).div_const _).sqrt
  exact A.mul (Complex.continuous_ofReal.comp C)

#print axioms etaRadical
#print axioms actual_fermion_eta_square
end AdS5CFT4.Perturbative.BetheFiniteG
