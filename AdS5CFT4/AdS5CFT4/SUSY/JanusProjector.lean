import AdS5CFT4.SUSY.JanusClifford
/-! All eight real local Janus Poincare parameters in the
original Majorana-Weyl spinor. The complement exchange is
the actual six-internal-Clifford volume B0 with square −1.
No abstract eight-spinor multiplicity is postulated. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Janus
open Matrix BigOperators
open Dyon RankWall
def P(s c:ℝ):M32:=(s:ℂ) • B1+(c:ℂ) • B2
lemma P_even(s c:ℝ):evenOp (P s c):=
 evenAdd (evenSmul _ even_B1) (evenSmul _ even_B2)
lemma P_real(s c:ℝ):realOperator (P s c):=
 realOp_add (realOp_real_smul _ _ real_B1) (realOp_real_smul _ _ real_B2)
lemma P_square(s c:ℝ)(h:s^2+c^2=1):P s c*P s c=1:=by
 unfold P
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,B1sq,B2sq,B12,B21,smul_neg]
 have E:((s:ℂ)*(s:ℂ)+(c:ℂ)*(c:ℂ))=1:=by exact_mod_cast (show s*s+c*c=1 by nlinarith)
 rw [show (s:ℂ)*(c:ℂ)=(c:ℂ)*(s:ℂ) by ring]
 calc
  _=((s:ℂ)*(s:ℂ)+(c:ℂ)*(c:ℂ)) • (1:M32):=by rw [add_smul];abel
  _=_:=by rw [E,one_smul]
lemma P_swap(s c:ℝ):P s c*B0= -(B0*P s c):=by
 unfold P
 rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,B10,B20,B01,B02]
 simp [smul_neg,add_comm]
lemma P_normal(s c:ℝ):P s c*N= -(N*P s c):=by
 unfold P
 rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,B1N,B2N]
 simp [smul_neg,add_comm]
def pOp(s c:ℝ):MWfixed→ₗ[ℝ]MWfixed:=
 realLinear16 (leftBlock (P s c)) (even_real_left _ (P_even s c) (P_real s c))
def bOp:MWfixed→ₗ[ℝ]MWfixed:=realLinear16 (leftBlock B0) (even_real_left _ even_B0 real_B0)
lemma pOp_sq(s c:ℝ)(h:s^2+c^2=1)(v:MWfixed):pOp s c (pOp s c v)=v:=by
 apply Subtype.ext
 apply left_inj_real
 change left (leftBlock (P s c) *ᵥ (leftBlock (P s c) *ᵥ v.val))=left v.val
 rw [←even_apply_left _ (P_even s c),←even_apply_left _ (P_even s c),Matrix.mulVec_mulVec,P_square s c h,Matrix.one_mulVec]
lemma bOp_sq(v:MWfixed):bOp (bOp v)= -v:=by
 apply Subtype.ext
 apply left_inj_real
 change left (leftBlock B0 *ᵥ (leftBlock B0 *ᵥ v.val))=left (-v.val)
 rw [←even_apply_left _ even_B0,←even_apply_left _ even_B0,Matrix.mulVec_mulVec,B0sq,
  Matrix.neg_mulVec,Matrix.one_mulVec,left_neg]
lemma pOp_swap(s c:ℝ)(v:MWfixed):pOp s c (bOp v)= -bOp (pOp s c v):=by
 apply Subtype.ext
 apply left_inj_real
 change left (leftBlock (P s c) *ᵥ (leftBlock B0 *ᵥ v.val))=left (-(leftBlock B0 *ᵥ (leftBlock (P s c) *ᵥ v.val)))
 rw [←even_apply_left _ (P_even s c),←even_apply_left _ even_B0,Matrix.mulVec_mulVec,P_swap,
  Matrix.neg_mulVec,←Matrix.mulVec_mulVec,left_neg,←even_apply_left _ even_B0,←even_apply_left _ (P_even s c)]
def preserved(ψ:ℝ):Submodule ℝ MWfixed:=signSpace (pOp (Real.sin ψ) (Real.cos ψ)) 1
theorem eight_parameters(ψ:ℝ):Module.finrank ℝ (preserved ψ)=8:=by
 have h:=Real.sin_sq_add_cos_sq ψ
 have H:=half_dimension (pOp (Real.sin ψ) (Real.cos ψ)) bOp (pOp_sq _ _ h) bOp_sq (pOp_swap _ _)
 have K:=LinearEquiv.finrank_eq (swapSigns (pOp (Real.sin ψ) (Real.cos ψ)) bOp bOp_sq (pOp_swap _ _))
 rw [K,MWfixed_real_dim] at H
 change Module.finrank ℝ (preserved ψ)+Module.finrank ℝ (preserved ψ)=16 at H
 omega
theorem physical_gate(ψ:ℝ)(v:MWfixed):v∈preserved ψ↔P (Real.sin ψ) (Real.cos ψ) *ᵥ left v.val=left v.val:=by
 unfold preserved
 rw [pos_mem,even_apply_left _ (P_even _ _)]
 constructor
 · intro h
   have E:=congrArg Subtype.val h
   change leftBlock (P (Real.sin ψ) (Real.cos ψ)) *ᵥ v.val=v.val at E
   exact congrArg left E
 · intro h
   apply Subtype.ext
   change leftBlock (P (Real.sin ψ) (Real.cos ψ)) *ᵥ v.val=v.val
   exact left_inj_real h
#print axioms P_square
#print axioms P_swap
#print axioms eight_parameters
#print axioms physical_gate
end AdS5CFT4.SUSY.IIBSpin.Janus
