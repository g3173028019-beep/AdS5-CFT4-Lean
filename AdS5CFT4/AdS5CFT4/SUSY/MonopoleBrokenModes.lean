import AdS5CFT4.SUSY.DyonFields
/-! The broken physical real Majorana–Weyl seed space of the unit
magnetic PS monopole. The actual radial variation is tested at a
nonzero point on the axis, not an assumed nonzero supersymmetric
orbit. Completeness of the spatial Dirac kernel is not asserted. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Dyon
open RankWall AdS5CFT4.Moduli.SU2Monopole

abbrev monopoleBroken:=signSpace (dyonOp 0 1) (-1)
lemma broken_real_dimension:Module.finrank ℝ monopoleBroken=8:=by
 have E:=LinearEquiv.finrank_eq (swapSigns (dyonOp 0 1) dyonSwap dyonSwap_sq (dyonOpSwap 0 1))
 exact E.trans (selected_real_dimension 0 1 (by norm_num))

lemma broken_full(ε:MWfixed)(h:ε∈monopoleBroken):dyonP 0 1 *ᵥ left ε.val= -left ε.val:=by
 rw [even_apply_left _ (dyon_even 0 1),←left_neg]
 have E:=congrArg Subtype.val ((neg_mem (dyonOp 0 1) ε).mp h)
 change leftBlock (dyonP 0 1) *ᵥ ε.val= -ε.val at E
 rw [E]

lemma broken_mode_nonzero {v r:ℝ}(vp:0<v)(rp:0<r)(ε:monopoleBroken)(h:ε≠0):
 ¬∀a:Fin 3,variation v 1 0 r (basis 0) a *ᵥ left ε.val.val=0:=by
 intro E
 have p:dyonP 0 1 *ᵥ left ε.val.val=left ε.val.val:=
    (actual_projection_axis vp (by norm_num) rp _).mp E
 rw [broken_full ε.val ε.prop] at p
 have vzero:left ε.val.val=0:=by
  have J:(2:ℂ) • left ε.val.val=0:=by
   calc
    _=left ε.val.val+left ε.val.val:=two_smul ℂ _
    _= -left ε.val.val+left ε.val.val:=congrArg (fun x:V32=>x+left ε.val.val) p.symm
    _=0:=neg_add_cancel _
  exact (smul_eq_zero.mp J).resolve_left (by norm_num)
 apply h
 apply Subtype.ext
 apply Subtype.ext
 apply left_inj_real
 simpa [left] using vzero

lemma broken_modes_injective {v r:ℝ}(vp:0<v)(rp:0<r):
 Function.Injective (fun ε:monopoleBroken=>fun a:Fin 3=>variation v 1 0 r (basis 0) a *ᵥ left ε.val.val):=by
 intro ε η h
 apply sub_eq_zero.mp
 by_contra H
 apply broken_mode_nonzero vp rp (ε-η) H
 intro a
 have L:=congrFun h a
 change variation v 1 0 r (basis 0) a *ᵥ left ε.val.val=variation v 1 0 r (basis 0) a *ᵥ left η.val.val at L
 change variation v 1 0 r (basis 0) a *ᵥ left (ε.val.val-η.val.val)=0
 rw [show left (ε.val.val-η.val.val)=left ε.val.val-left η.val.val by
       ext i;cases i <;> simp [left]]
 rw [Matrix.mulVec_sub,L,sub_self]

#print axioms broken_real_dimension
#print axioms broken_modes_injective
end AdS5CFT4.SUSY.IIBSpin.Dyon
