import AdS5CFT4.Perturbative.SL2FiniteGPhaseCorrection

/-! True exterior roots of the uniformizing equation for the same
physical momentum and g, independently of any parameter assignment
in the SL(2) form factor. The shifted equations and marker are literal,
and the exterior solution is unique. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep

theorem amp_nonzero {g p:ℝ}(G:g≠0)(P:Real.sin (p/2)≠0):amplitude g p≠0:=by
  unfold amplitude ρ
  exact mul_ne_zero G (div_ne_zero (mul_ne_zero (by norm_num) P) (by linarith [energy_pos g p]))

theorem amp_forms {g p:ℝ}(G:g≠0)(P:Real.sin (p/2)≠0):
    amplitude g p=(energy g p-1)/(4*g*Real.sin (p/2)) ∧
    (amplitude g p)⁻¹=(energy g p+1)/(4*g*Real.sin (p/2)):=by
  have E:energy g p^2=1+16*g^2*Real.sin (p/2)^2:=by unfold energy;rw [Real.sq_sqrt (by positivity)]
  have N:1+energy g p≠0:=by linarith [energy_pos g p]
  have T:4*g*Real.sin (p/2)≠0:=by positivity
  have M:amplitude g p=(4*g*Real.sin (p/2))/(1+energy g p):=by unfold amplitude ρ;ring
  constructor
  · rw [M];field_simp [T,N];nlinarith only [E]
  · rw [M,inv_div,add_comm]

theorem phase_components_real(t:ℝ):phase t=(Real.cos t:ℂ)+(Real.sin t:ℂ)*I:=by
  unfold phase
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

theorem phase_inv_flip(t:ℝ):(phase t)⁻¹=phase (-t):=by
  have E:phase t*phase (-t)=1:=by rw [←phase_add,add_neg_cancel];simp [phase]
  exact (inv_eq_of_mul_eq_one_right E)

theorem physical_xp_uniform {g p:ℝ}(G:g≠0)(P:Real.sin (p/2)≠0):
    (g:ℂ)*((invPlus g p)⁻¹+invPlus g p)=(rapidity g p:ℂ)+I/2:=by
  have A:=amp_forms G P
  have T:(4:ℝ)*g*Real.sin (p/2)≠0:=mul_ne_zero (mul_ne_zero (by norm_num) G) P
  have U:g*((amplitude g p)⁻¹+amplitude g p)=energy g p/(2*Real.sin (p/2)):=by
    rw [A.2,A.1];field_simp [G,P,T] <;>ring
  have V:g*((amplitude g p)⁻¹-amplitude g p)=1/(2*Real.sin (p/2)):=by
    rw [A.2,A.1];field_simp [G,P,T] <;>ring
  change (g:ℂ)*((((amplitude g p:ℝ):ℂ)*phase (-(p/2)))⁻¹+((amplitude g p:ℝ):ℂ)*phase (-(p/2)))=_
  rw [mul_inv_rev,phase_inv_flip,neg_neg,←Complex.ofReal_inv,phase_components_real,phase_components_real,
    Real.sin_neg,Real.cos_neg]
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
    unfold rapidity
    linear_combination Real.cos (p/2)*U
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
    have E:=congrArg (fun x:ℝ=>x*Real.sin (p/2)) V
    change g*((amplitude g p)⁻¹-amplitude g p)*Real.sin (p/2)=
      (1/(2*Real.sin (p/2)))*Real.sin (p/2) at E
    rw [show (1/(2*Real.sin (p/2)))*Real.sin (p/2)=1/2 by field_simp [P]] at E
    linear_combination E

theorem invPlus_flip(g p:ℝ):invPlus g (-p)= -invMinus g p:=by
  change (amplitude g (-p):ℂ)*phase (-((-p)/2))= -((amplitude g p:ℂ)*phase (p/2))
  rw [amp_odd,Complex.ofReal_neg,show -((-p)/2)=p/2 by ring,neg_mul]

theorem physical_xm_uniform {g p:ℝ}(G:g≠0)(P:Real.sin (p/2)≠0):
    (g:ℂ)*((invMinus g p)⁻¹+invMinus g p)=(rapidity g p:ℂ)-I/2:=by
  have N:Real.sin (-p/2)≠0:=by rw [show -p/2= -(p/2) by ring,Real.sin_neg];exact neg_ne_zero.mpr P
  have H:=physical_xp_uniform G N
  rw [invPlus_flip,inv_neg,rapidity_odd,Complex.ofReal_neg] at H
  linear_combination -H

theorem physical_xp_exterior {g p:ℝ}(G:g≠0)(P:Real.sin (p/2)≠0):
    1<‖(invPlus g p)⁻¹‖:=by
  rw [norm_inv,invPlus_modulus]
  exact (one_lt_inv₀ (abs_pos.mpr (amp_nonzero G P))).mpr (amplitude_abs_lt_one _ _)

theorem physical_xm_exterior {g p:ℝ}(G:g≠0)(P:Real.sin (p/2)≠0):
    1<‖(invMinus g p)⁻¹‖:=by
  rw [norm_inv,invMinus_modulus]
  exact (one_lt_inv₀ (abs_pos.mpr (amp_nonzero G P))).mpr (amplitude_abs_lt_one _ _)

theorem unique_exterior_root {g:ℝ}{x y:ℂ}(G:g≠0)(X:1<‖x‖)(Y:1<‖y‖)
    (E:(g:ℂ)*(x+x⁻¹)=(g:ℂ)*(y+y⁻¹)):x=y:=by
  have A:x≠0:=norm_pos_iff.mp (by linarith)
  have B:y≠0:=norm_pos_iff.mp (by linarith)
  have C:x*y-1≠0:=by
    intro F
    have H:x*y=1:=sub_eq_zero.mp F
    have Z:=congrArg norm H
    rw [norm_mul,norm_one] at Z
    have W:1<‖x‖*‖y‖:=by nlinarith [mul_pos (sub_pos.mpr X) (sub_pos.mpr Y)]
    linarith
  have T:x+x⁻¹=y+y⁻¹:=mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr G) E
  field_simp [A,B] at T
  have F:(x-y)*(x*y-1)=0:=by linear_combination T
  exact sub_eq_zero.mp ((mul_eq_zero.mp F).resolve_right C)

#print axioms physical_xp_uniform
#print axioms physical_xm_uniform
#print axioms unique_exterior_root
end AdS5CFT4.Perturbative.BetheFiniteG
