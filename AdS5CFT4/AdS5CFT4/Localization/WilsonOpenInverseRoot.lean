import AdS5CFT4.Localization.WilsonBoundaryPhysicalPhase
import AdS5CFT4.Localization.WilsonOpenBESBound
import AdS5CFT4.Perturbative.SL2FiniteGExteriorRapidity
/-! Physical inverse roots extend smoothly through zero momentum,
so the actual open-chain boundary phase can be controlled without
an artificial small-momentum or divergent-root cutoff. -/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.BES Perturbative.MagnonRep BoundaryDressing
open CurvatureContour (z)
open CuspLaurent (char)

lemma phase_norm(t:ℝ):‖phase t‖=1:=by unfold phase;exact Complex.norm_exp_ofReal_mul_I t
lemma phase_diff(p q:ℝ):‖phase p-phase q‖≤|p-q|:=by
  have E:phase p-phase q=phase q*(phase (p-q)-1):=by rw [mul_sub,mul_one,←phase_add,show q+(p-q)=p by ring]
  rw [E,norm_mul,phase_norm,one_mul]
  unfold phase
  rw [mul_comm ((p-q:ℝ):ℂ) I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
  have H:=(Real.abs_sin_le_abs (x:=(p-q)/2))
  rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ))] at H
  linarith

lemma invplus_lip(g p q:ℝ):‖invPlus g p-invPlus g q‖≤(ampCap g+1)*|p-q|:=by
  change ‖(amplitude g p:ℂ)*phase (-(p/2))-(amplitude g q:ℂ)*phase (-(q/2))‖≤_
  rw [show (amplitude g p:ℂ)*phase (-(p/2))-(amplitude g q:ℂ)*phase (-(q/2))=
    ((amplitude g p:ℂ)-(amplitude g q:ℂ))*phase (-(p/2))+(amplitude g q:ℂ)*(phase (-(p/2))-phase (-(q/2))) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have H:=phase_diff (-(p/2)) (-(q/2))
  rw [show -(p/2)- -(q/2)= -(p-q)/2 by ring,abs_div,abs_neg,abs_of_pos (by norm_num:0<(2:ℝ))] at H
  have A:=amplitude_diff g p q
  have E:=mul_le_mul (amplitude_abs_lt_one g q).le H (norm_nonneg _) (by norm_num:0≤(1:ℝ))
  nlinarith [abs_nonneg (p-q)]

lemma invplus_rad(g p:ℝ):‖invPlus g p‖≤rad g:=by rw [invPlus_modulus];exact amp_rad _ _
lemma invminus_rad(g p:ℝ):‖invMinus g p‖≤rad g:=by rw [invMinus_modulus];exact amp_rad _ _

lemma invminus_conj(g p:ℝ):invMinus g p=conj (invPlus g p):=by
  change (amplitude g p:ℂ)*phase (p/2)=conj ((amplitude g p:ℂ)*phase (-(p/2)))
  rw [map_mul,Complex.conj_ofReal]
  congr 1
  unfold phase
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  congr 1
  ring

lemma radius_formula{g s:ℝ}(G:0<g)(S:s∈Ioo 0 (1/4)):
    pRadius g s=(energy g (2*angle s)+1)/(4*g*Real.sin (angle s)):=by
  have T:0<4*g*Real.sin (angle s):=by positivity [pSin_pos S]
  have E:energy g (2*angle s)^2=1+(4*g*Real.sin (angle s))^2:=by
    unfold energy
    rw [Real.sq_sqrt (by positivity),mul_div_cancel_left₀ _ (by norm_num:(2:ℝ)≠0)]
    ring
  have Z:(4*g*Real.sin (angle s))*pDelta g s=1:=by unfold pDelta;exact mul_one_div_cancel T.ne'
  have A:(4*g*Real.sin (angle s))*B (pDelta g s)=energy g (2*angle s):=by
    apply (sq_eq_sq₀ (mul_nonneg T.le (Real.sqrt_nonneg _)) (energy_pos _ _).le).1
    rw [mul_pow,Real.sq_sqrt (by positivity),E,mul_add,mul_one,←mul_pow,Z]
    ring
  apply (eq_div_iff T.ne').2
  unfold pRadius
  rw [add_mul,mul_comm _ (4*g*Real.sin (angle s)),Z,mul_comm _ (4*g*Real.sin (angle s)),A]
  ring

lemma z_phase(s:ℝ):z s=phase (angle s):=by unfold z char phase angle;push_cast;congr 1;ring
lemma physical_inverse{g s:ℝ}(G:0<g)(S:s∈Ioo 0 (1/4)):
    invPlus g (2*angle s)=(pPlus g s)⁻¹:=by
  have A:= (Perturbative.BetheFiniteG.amp_forms G.ne' (show Real.sin (2*angle s/2)≠0 by rw [show 2*angle s/2=angle s by ring];exact (pSin_pos S).ne')).2
  rw [show 2*angle s/2=angle s by ring] at A
  have R:amplitude g (2*angle s)=(pRadius g s)⁻¹:=by
    rw [radius_formula G S,←A,inv_inv]
  change (amplitude g (2*angle s):ℂ)*phase (-(2*angle s/2))=((pRadius g s:ℂ)*z s)⁻¹
  rw [R,mul_inv_rev,←Complex.ofReal_inv,z_phase, Perturbative.BetheFiniteG.phase_inv_flip,show 2*angle s/2=angle s by ring,mul_comm]

lemma physical_inverse_minus{g s:ℝ}(G:0<g)(S:s∈Ioo 0 (1/4)):
    invMinus g (2*angle s)=(pMinus g s)⁻¹:=by
  rw [invminus_conj,physical_inverse G S,pMinus]
  exact map_inv₀ (starRingEnd ℂ) _

#print axioms invplus_lip
#print axioms physical_inverse
#print axioms physical_inverse_minus
end AdS5CFT4.Localization.WilsonOpen
