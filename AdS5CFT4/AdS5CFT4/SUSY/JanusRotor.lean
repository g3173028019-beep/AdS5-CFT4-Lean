import AdS5CFT4.SUSY.JanusProjector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
/-! Actual continuously rotating Majorana-Weyl Janus spinor.
The source Γ0123 is represented by the oriented wallVolume,
whose positive-chiral action was measured as −B0. Thus the
local transport equation has the physical ψ'/2 coefficient. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Janus
open Matrix BigOperators
open Dyon
def rot(ψ:ℝ):M32:=(Real.cos (ψ/2):ℂ) • (1:M32)-(Real.sin (ψ/2):ℂ) • B0
lemma rot_even(ψ:ℝ):evenOp (rot ψ):=by
 unfold rot evenOp
 rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,show chirality*B0=B0*chirality from even_B0]
lemma rot_real(ψ:ℝ):realOperator (rot ψ):=by
 have H:rot ψ=(Real.cos (ψ/2):ℂ) • (1:M32)+(((-Real.sin (ψ/2)):ℝ):ℂ) • B0:=by
  unfold rot;rw [sub_eq_add_neg,←neg_smul];rfl
 rw [H]
 apply realOp_add (realOp_real_smul _ _ (by intro v;simp))
 exact realOp_real_smul _ _ real_B0
lemma rot_inv(ψ:ℝ):rot ψ*rot (-ψ)=1:=by
 have H:(Real.cos (ψ/2):ℂ)*(Real.cos (ψ/2):ℂ)+(Real.sin (ψ/2):ℂ)*(Real.sin (ψ/2):ℂ)=1:=by
  exact_mod_cast (show Real.cos (ψ/2)*Real.cos (ψ/2)+Real.sin (ψ/2)*Real.sin (ψ/2)=1 by
   nlinarith [Real.sin_sq_add_cos_sq (ψ/2)])
 unfold rot
 rw [show -ψ/2= -(ψ/2) by ring,Real.cos_neg,Real.sin_neg]
 push_cast
 simp only [neg_smul,sub_neg_eq_add,sub_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
    one_mul,mul_one,B0sq,smul_neg]
 calc
  _=((Real.cos (ψ/2):ℂ)*(Real.cos (ψ/2):ℂ)+(Real.sin (ψ/2):ℂ)*(Real.sin (ψ/2):ℂ)) • (1:M32):=by
    module
  _=_:=by rw [H,one_smul]
lemma gate_rot(ψ:ℝ):P (Real.sin ψ) (Real.cos ψ)*rot ψ=rot ψ*B2:=by
 have S:(Real.sin ψ:ℂ)*(Real.cos (ψ/2):ℂ)-(Real.cos ψ:ℂ)*(Real.sin (ψ/2):ℂ)=Real.sin (ψ/2):=by
  exact_mod_cast (show Real.sin ψ*Real.cos (ψ/2)-Real.cos ψ*Real.sin (ψ/2)=Real.sin (ψ/2) by
   rw [←Real.sin_sub,show ψ-ψ/2=ψ/2 by ring])
 have C:(Real.cos ψ:ℂ)*(Real.cos (ψ/2):ℂ)+(Real.sin ψ:ℂ)*(Real.sin (ψ/2):ℂ)=Real.cos (ψ/2):=by
  exact_mod_cast (show Real.cos ψ*Real.cos (ψ/2)+Real.sin ψ*Real.sin (ψ/2)=Real.cos (ψ/2) by
   rw [←Real.cos_sub,show ψ-ψ/2=ψ/2 by ring])
 unfold P rot
 calc
  _=((Real.sin ψ:ℂ)*(Real.cos (ψ/2):ℂ)-(Real.cos ψ:ℂ)*(Real.sin (ψ/2):ℂ)) • B1+
      ((Real.cos ψ:ℂ)*(Real.cos (ψ/2):ℂ)+(Real.sin ψ:ℂ)*(Real.sin (ψ/2):ℂ)) • B2:=by
   simp only [mul_sub,add_mul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_one,B10,B20,smul_neg]
   module
  _=_:=by
   rw [S,C,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,B02,smul_neg,sub_neg_eq_add,add_comm]
def seed(ψ:ℝ)(v:V32):V32:=rot ψ*ᵥ v
lemma seed_gate(ψ:ℝ)(v:V32)(h:B2*ᵥ v=v):
 P (Real.sin ψ) (Real.cos ψ)*ᵥ seed ψ v=seed ψ v:=by
 rw [seed,Matrix.mulVec_mulVec,gate_rot,←Matrix.mulVec_mulVec,h]
lemma seed_real(ψ:ℝ)(v:V32)(h:majoranaC v=v):majoranaC (seed ψ v)=seed ψ v:=by
 rw [seed,rot_real ψ,h]
lemma seed_chiral(ψ:ℝ)(v:V32)(h:chirality*ᵥ v=v):chirality*ᵥ seed ψ v=seed ψ v:=by
 rw [seed,Matrix.mulVec_mulVec,show chirality*rot ψ=rot ψ*chirality from rot_even ψ,←Matrix.mulVec_mulVec,h]
lemma seed_read(ψ:ℝ)(v:V32):seed ψ v=Real.cos (ψ/2) • v-Real.sin (ψ/2) • (B0*ᵥ v):=by
 unfold seed rot
 rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
 rfl
lemma B0_seed(ψ:ℝ)(v:V32):
 B0*ᵥ seed ψ v=Real.cos (ψ/2) • (B0*ᵥ v)+Real.sin (ψ/2) • v:=by
 rw [seed_read,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,B0sq,Matrix.neg_mulVec,Matrix.one_mulVec,smul_neg,sub_neg_eq_add]
lemma seed_rhs(ψ d:ℝ)(v:V32)(ch:chirality*ᵥ v=v):
 (d/2) • (wallVolume*ᵥ seed ψ v)=
 (-Real.sin (ψ/2)*(d/2)) • v-(Real.cos (ψ/2)*(d/2)) • (B0*ᵥ v):=by
 rw [wallVolume_chiral _ (seed_chiral _ _ ch),B0_seed,smul_neg,smul_add,smul_smul,smul_smul]
 module
#print axioms rot_inv
#print axioms gate_rot
#print axioms seed_gate
#print axioms seed_rhs
end AdS5CFT4.SUSY.IIBSpin.Janus
