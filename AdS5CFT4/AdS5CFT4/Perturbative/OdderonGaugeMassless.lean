import AdS5CFT4.Perturbative.OdderonForwardSpectrum
/-! # A massless first-order IIB external form has zero three-form
Invert the real coordinate Lorentzian Hodge on actual increasing slots.
This is necessary even before asking about allowed boundary gauge. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators

theorem massless_closed_slot {L:ℝ}(H:0<L)(B:Field)(x:Chart)(X:0<x 4)
    (M:massOp L B=cscale 0 B)(J:Slot)(JJ:J.card=3):d5 B x J=0:=by
  have V:=congrFun (congrFun M x) Jᶜ
  unfold massOp cscale starFieldA starA at V
  rw [compl_compl,zero_mul] at V
  have G:0<aScale L x:=div_pos H X
  have A:hScale (aScale L x) 3≠0:=by unfold hScale;positivity
  have S:signA J≠0:=by
    have E:=sign_square Jᶜ (by simp [Finset.card_compl,JJ])
    rw [compl_compl] at E
    intro K;rw [K,zero_mul] at E;contradiction
  have SQ:(signA J:ℂ)≠0:=by exact_mod_cast S
  exact (mul_eq_zero.mp ((mul_eq_zero.mp V).resolve_left I_ne_zero)).resolve_left
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr A) SQ)

end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.massless_closed_slot
