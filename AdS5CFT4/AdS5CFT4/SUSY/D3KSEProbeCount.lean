import AdS5CFT4.SUSY.D3KSEProbeAlgebra
/-! Actual common 16/0/8 real KSE seed counts of the
selected positively oriented static probe, reversed
orientation probe, and orthogonal 4-ND D3'. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators RankWall Dyon
open AdS5CFT4.Moduli
lemma restrict_gate(O:M32)(ev:evenOp O)(comm:gate*O=O*gate)(v:selected):
 leftBlock O*ᵥ v.val∈selected:=by
 apply (selected_gate _).mpr
 rw [←even_apply_left _ ev,Matrix.mulVec_mulVec,comm,←Matrix.mulVec_mulVec,
  (selected_gate v.val).mp v.property,Matrix.mulVec_neg]
def restrictOp(O:M32)(ev:evenOp O)(comm:gate*O=O*gate):selected→ₗ[ℝ]selected where
 toFun v:=⟨leftBlock O*ᵥ v.val,restrict_gate O ev comm v⟩
 map_add' v w:=by
  apply Subtype.ext
  change leftBlock O*ᵥ (v.val+w.val)=leftBlock O*ᵥ v.val+leftBlock O*ᵥ w.val
  exact Matrix.mulVec_add _ _ _
 map_smul' a v:=by
  apply Subtype.ext
  change leftBlock O*ᵥ (a • v.val)=a • (leftBlock O*ᵥ v.val)
  exact Matrix.mulVec_smul _ _ _
def Qop:selected→ₗ[ℝ]selected:=restrictOp orthGate orthGate_even gates_commute
def Rop:selected→ₗ[ℝ]selected:=restrictOp orthSwap orthSwap_even swap_background
lemma Qop_sq(v:selected):Qop (Qop v)=v:=by
 apply Subtype.ext;apply left_inj_real
 change left (leftBlock orthGate*ᵥ (leftBlock orthGate*ᵥ v.val))=left v.val
 rw [←even_apply_left _ orthGate_even,←even_apply_left _ orthGate_even,Matrix.mulVec_mulVec,orthGate_sq,Matrix.one_mulVec]
lemma Rop_sq(v:selected):Rop (Rop v)= -v:=by
 apply Subtype.ext;apply left_inj_real
 change left (leftBlock orthSwap*ᵥ (leftBlock orthSwap*ᵥ v.val))=left (-v.val)
 rw [←even_apply_left _ orthSwap_even,←even_apply_left _ orthSwap_even,Matrix.mulVec_mulVec,orthSwap_sq,Matrix.neg_mulVec,Matrix.one_mulVec,left_neg]
lemma Qop_Rop(v:selected):Qop (Rop v)= -Rop (Qop v):=by
 apply Subtype.ext;apply left_inj_real
 change left (leftBlock orthGate*ᵥ (leftBlock orthSwap*ᵥ v.val))=left (-(leftBlock orthSwap*ᵥ (leftBlock orthGate*ᵥ v.val)))
 rw [←even_apply_left _ orthGate_even,←even_apply_left _ orthSwap_even,Matrix.mulVec_mulVec,swap_orth,
 Matrix.neg_mulVec,←Matrix.mulVec_mulVec,left_neg,←even_apply_left _ orthSwap_even,←even_apply_left _ orthGate_even]
def orthSelected:Submodule ℝ selected:=signSpace Qop (-1)
theorem actual_orth_eight:Module.finrank ℝ orthSelected=8:=by
 have H:=half_dimension Qop Rop Qop_sq Rop_sq Qop_Rop
 rw [actual_16] at H
 change Module.finrank ℝ orthSelected+Module.finrank ℝ orthSelected=16 at H
 omega
lemma orthSelected_gate(v:selected):v∈orthSelected↔orthGate*ᵥ left v.val= -(left v.val):=by
 unfold orthSelected
 rw [RankWall.neg_mem,even_apply_left _ orthGate_even,←left_neg]
 constructor
 · intro H
   have E:=congrArg (fun w:selected=>w.val) H
   change leftBlock orthGate*ᵥ v.val= -v.val at E
   exact congrArg left E
 · intro H
   apply Subtype.ext
   change leftBlock orthGate*ᵥ v.val= -v.val
   exact left_inj_real H
def physicalProbeSeed(A:D3Transverse→ℝ)(y:D3Transverse)(v:selected):V32:=epsWarp A y (left v.val)
theorem actual_parallel_all(A:D3Transverse→ℝ)(y:D3Transverse)(v:selected):
 kappa (A y) parIndex*ᵥ physicalProbeSeed A y v=physicalProbeSeed A y v:=by
 rw [actual_parallel_kappa,Matrix.neg_mulVec]
 exact (neg_eq_iff_eq_neg.mpr (warp_gate A y _ ((selected_gate _).mp v.property)))
theorem actual_anti_none(A:D3Transverse→ℝ)(y:D3Transverse)(v:selected):
 (-kappa (A y) parIndex)*ᵥ physicalProbeSeed A y v=physicalProbeSeed A y v↔v=0:=by
 constructor
 · intro H
   rw [Matrix.neg_mulVec,actual_parallel_all] at H
   have E:physicalProbeSeed A y v=0:=by
    have F:physicalProbeSeed A y v+physicalProbeSeed A y v=0:=by
     nth_rw 2 [←H]
     exact add_neg_cancel _
    have F2:(2:ℝ) • physicalProbeSeed A y v=0:=by rw [two_smul,F]
    exact (smul_eq_zero.mp F2).resolve_left (by norm_num)
   apply Subtype.ext
   have F:= (smul_eq_zero.mp E).resolve_left (Real.exp_pos _).ne'
   exact left_inj_real (F.trans ((show left (0:V16)=0 by ext a;cases a <;>simp [left])).symm)
 · rintro rfl
   have F:physicalProbeSeed A y 0=0:=by unfold physicalProbeSeed epsWarp;ext a;cases a <;>simp [left]
   rw [F,Matrix.mulVec_zero]
theorem actual_orth_iff(A:D3Transverse→ℝ)(y:D3Transverse)(v:selected):
 kappa (A y) orthIndex*ᵥ physicalProbeSeed A y v=physicalProbeSeed A y v↔v∈orthSelected:=by
 rw [actual_orth_kappa,Matrix.neg_mulVec,orthSelected_gate]
 unfold physicalProbeSeed epsWarp
 rw [Matrix.mulVec_smul,←smul_neg]
 have h:(Real.exp (-A y/2))≠0:=(Real.exp_pos _).ne'
 rw [(smul_right_injective V32 h).eq_iff]
 exact neg_eq_iff_eq_neg
#print axioms actual_orth_eight
#print axioms actual_parallel_all
#print axioms actual_anti_none
#print axioms actual_orth_iff
end AdS5CFT4.SUSY.IIBSpin.WarpD3
