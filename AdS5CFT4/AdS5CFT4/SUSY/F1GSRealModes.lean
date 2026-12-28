import AdS5CFT4.SUSY.F1GSOperator
import AdS5CFT4.SUSY.RankWallCount
/-! The gauge-fixed worldsheet fermion is a *real MW fluctuation*
(16 real components), not the space of preserved supersymmetry
parameters. Its radial involution P=iΓ₀ has complementary
eight-real-component eigenspaces, with actual Clifford swap iΓ_r.
Reuse the general real half-count already proved in RankWallCount. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.F1GS
open RankWall

def S:M16:=Complex.I • R
lemma S_sq:S*S= -1:=by rw [S,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,R2,neg_one_smul]
lemma PS_anti:P*S= -(S*P):=by
 rw [S,mul_smul_comm,smul_mul_assoc,P_anti_R,smul_neg]
lemma P_real(v:V16):majorana16 (P *ᵥ v)=P *ᵥ majorana16 v:=by
 rw [P,Matrix.smul_mulVec,majorana16_smul,G0,majorana_chiral_lower_anti,
    show star Complex.I= -Complex.I by simp,neg_smul,smul_neg,neg_neg,Matrix.smul_mulVec]
lemma S_real(v:V16):majorana16 (S *ᵥ v)=S *ᵥ majorana16 v:=by
 rw [S,Matrix.smul_mulVec,majorana16_smul,R,←lower_radial,majorana_chiral_lower_anti,
    show star Complex.I= -Complex.I by simp,neg_smul,smul_neg,neg_neg,Matrix.smul_mulVec]
def radialP:=realLinear16 P P_real
def radialS:=realLinear16 S S_real
lemma radialP2(v:MWfixed):radialP (radialP v)=v:=by
 apply Subtype.ext
 change P *ᵥ (P *ᵥ v.val)=v.val
 rw [Matrix.mulVec_mulVec,P_sq,Matrix.one_mulVec]
lemma radialS2(v:MWfixed):radialS (radialS v)= -v:=by
 apply Subtype.ext
 change S *ᵥ (S *ᵥ v.val)= -v.val
 rw [Matrix.mulVec_mulVec,S_sq,Matrix.neg_mulVec,Matrix.one_mulVec]
lemma radialPS(v:MWfixed):radialP (radialS v)= -radialS (radialP v):=by
 apply Subtype.ext
 change P *ᵥ (S *ᵥ v.val)= -(S *ᵥ (P *ᵥ v.val))
 rw [Matrix.mulVec_mulVec,PS_anti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec]

abbrev SourceMode:=signSpace radialP (-1)
abbrev ResponseMode:=signSpace radialP 1
theorem source_eight:Module.finrank ℝ SourceMode=8:=by
 have H:=half_dimension radialP radialS radialP2 radialS2 radialPS
 rw [MWfixed_real_dim] at H
 change Module.finrank ℝ SourceMode+Module.finrank ℝ SourceMode=16 at H
 omega
theorem response_eight:Module.finrank ℝ ResponseMode=8:=by
 rw [←LinearEquiv.finrank_eq (swapSigns radialP radialS radialS2 radialPS)]
 exact source_eight
theorem complete_radial_decomposition:IsCompl SourceMode ResponseMode:=complementary radialP radialP2
lemma source_eigen(v:SourceMode):P *ᵥ v.val.val= -v.val.val:=
 congrArg Subtype.val ((neg_mem radialP v.val).mp v.property)
lemma response_eigen(v:ResponseMode):P *ᵥ v.val.val=v.val.val:=
 congrArg Subtype.val ((pos_mem radialP v.val).mp v.property)

#print axioms source_eight
#print axioms response_eight
#print axioms complete_radial_decomposition
end AdS5CFT4.SUSY.IIBSpin.F1GS
