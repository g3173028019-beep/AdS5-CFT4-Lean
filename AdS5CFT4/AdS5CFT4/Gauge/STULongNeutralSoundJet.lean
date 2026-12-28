import AdS5CFT4.Gauge.STULongNeutralSoundAlgebra
import AdS5CFT4.Gauge.STULongUVGaugeRead
/-! Actual derivative chain of the physical gauge invariant on
the neutral comparison solution. The second-order equation
has a real negative leading coefficient and positive restoring
term at the selected Euclidean frequency and real momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU Set
theorem nBlack_jet(t:ℝ):HasDerivAt (fun t:ℝ=>nBlack (t:ℂ)) (-4*(t:ℂ)^3) t:=by
  convert (hasDerivAt_const t (1:ℂ)).sub (((hasDerivAt_id' t).ofReal_comp).pow 4) using 1 <;> first | rfl | (funext r;norm_num [nBlack,Pi.sub_apply]) | (norm_num [nBlack] <;>ring)
theorem nDen_jet(t:ℝ):HasDerivAt (fun t:ℝ=>nDen (t:ℂ)) (-16*(t:ℂ)^3) t:=by
  convert (hasDerivAt_const t (15:ℂ)).sub ((((hasDerivAt_id' t).ofReal_comp).pow 4).const_mul 4) using 1 <;> first | rfl | (funext r;norm_num [nDen,Pi.sub_apply] <;>ring) | (norm_num [nDen] <;>ring)
theorem nZ_actual_deriv{y:ℝ→State15}{dy:State15}{t:ℝ}(H:HasDerivAt y dy t):
    HasDerivAt (fun t:ℝ=>nZ (t:ℂ) (y t)) (nZpart (t:ℂ) (y t)+nZ (t:ℂ) dy) t:=by
  have U:=hasDerivAt_pi.mp H (0:Fin 15)
  have V:=hasDerivAt_pi.mp H (1:Fin 15)
  have W:=hasDerivAt_pi.mp H (2:Fin 15)
  have B:=hasDerivAt_pi.mp H (3:Fin 15)
  have T:=(hasDerivAt_id' t).ofReal_comp
  have C:=((((T.pow 6).const_mul 32).sub ((T.pow 2).const_mul 120)).mul B)
  have E:=((((nBlack_jet t).const_mul 16).mul U).sub (V.const_mul (16*I))).add (W.const_mul 4)
  convert E.add C using 1
  · funext r;norm_num [nZ,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply] <;>ring
  · norm_num [nZ,nZpart] <;>ring
theorem nZ1_actual_deriv{y:ℝ→State15}{dy:State15}{t:ℝ}
    (F:nBlack (t:ℂ)≠0)(H:HasDerivAt y dy t):
    HasDerivAt (fun t:ℝ=>nZ1 (t:ℂ) (y t)) (nZ1part (t:ℂ) (y t)+nZ1 (t:ℂ) dy) t:=by
  have U:=hasDerivAt_pi.mp H (0:Fin 15)
  have V:=hasDerivAt_pi.mp H (1:Fin 15)
  have W:=hasDerivAt_pi.mp H (2:Fin 15)
  have B:=hasDerivAt_pi.mp H (3:Fin 15)
  have G:=hasDerivAt_pi.mp H (4:Fin 15)
  have T:=(hasDerivAt_id' t).ofReal_comp
  have E:=(((T.pow 3).const_mul (-32)).mul U)
  have K:=(((((T.pow 3).const_mul (32*I)).mul V).sub (((T.pow 3).const_mul 8).mul W)).div (nBlack_jet t) F)
  have L:=((T.const_mul 8).mul (nDen_jet t)).mul ((B.const_mul 2).add G)
  convert (E.add K).add L using 1
  · funext r;norm_num [nZ1,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.pow_apply] <;>ring
  · norm_num [nZ1,nZ1part,nDen] <;>field_simp [F] <;>ring
theorem actual_neutral_sound_ode{y:ℝ→State15}
    (H:∀t∈Ioo (0:ℝ) 1,HasDerivAt y ((t⁻¹:ℝ) • nRHS (t:ℂ) (y t)) t)
    {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun t:ℝ=>nZ (t:ℂ) (y t)) (nZ1 (t:ℂ) (y t)) t∧
    HasDerivAt (fun t:ℝ=>nZ1 (t:ℂ) (y t))
      (-(nBB (t:ℂ)*nZ1 (t:ℂ) (y t)+nCC (t:ℂ)*nZ (t:ℂ) (y t))/nAA (t:ℂ)) t:=by
  obtain ⟨F,D⟩:=neutral_notzero ht.1 ht.2
  have tn:(t:ℂ)≠0:=ofReal_ne_zero.mpr ht.1.ne'
  have V:=neutral_field_velocity ht.1 (H t ht)
  refine ⟨(nZ_actual_deriv V).congr_deriv (actual_neutral_sound_first _ tn F D _),?_⟩
  apply (nZ1_actual_deriv F V).congr_deriv
  have A:nAA (t:ℂ)≠0:=by unfold nAA;exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ F)) D) (by norm_num)
  apply (eq_div_iff A).mpr
  have E:=actual_neutral_sound_second _ tn F D (y t)
  linear_combination E
theorem nZ_actual_gauge(t:ℝ)(F:nBlack (t:ℂ)≠0)(a:State15):
    uvSound (physicalUV (0:Charge) 1 t) (t:ℂ) 2 (I*4) a=nZ (t:ℂ) a:=by
  rw [neutral_uv_coeff t F]
  norm_num [uvSound,uvFixT,uvFixZ,nJ,nAlpha,nZ]
  have FN:1-(t:ℂ)^4≠0:=F
  unfold nBlack
  field_simp [FN]
  ring_nf
  simp [I_sq] <;>ring
#print axioms actual_neutral_sound_ode
#print axioms nZ_actual_gauge
end AdS5CFT4.Gauge.STULongDual
