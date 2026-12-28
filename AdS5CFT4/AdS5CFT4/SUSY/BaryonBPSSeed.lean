import AdS5CFT4.SUSY.BaryonBPSClifford
import AdS5CFT4.SUSY.SchurF1KappaRadial

/-! Genuine real eight-parameter D3/F1 seed family. The D3 and
radial F1 projection are actual lower-time volumes already
measured in the original DBI metric. Positive IIB chirality and
the actual Majorana structure are retained; the anticommutation
of these real volume matrices counts the independent parameters,
not merely a complex count. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin.Baryon
open RankWall

lemma f1_d3_anti:f1J*d3CliffVolume16= -(d3CliffVolume16*f1J):=by
 unfold d3CliffVolume16
 rw [mul_smul_comm,radial_J_anti,smul_mul_assoc,smul_neg]

def f1Real:MWfixed→ₗ[ℝ]MWfixed:=realLinear16 f1J f1J_real
def d3Real:MWfixed→ₗ[ℝ]MWfixed:=realLinear16 d3CliffVolume16 d3Cliff_real
lemma f1Real_sq(v:MWfixed):f1Real (f1Real v)=v:=by
 apply Subtype.ext
 change f1J *ᵥ (f1J *ᵥ v.val)=v.val
 rw [Matrix.mulVec_mulVec,f1J_square,Matrix.one_mulVec]
lemma d3Real_sq(v:MWfixed):d3Real (d3Real v)= -v:=by exact d3_MW_square v
lemma f1d3_exchange(v:MWfixed):f1Real (d3Real v)= -d3Real (f1Real v):=by
 apply Subtype.ext
 change f1J *ᵥ (d3CliffVolume16 *ᵥ v.val)= -(d3CliffVolume16 *ᵥ (f1J *ᵥ v.val))
 rw [Matrix.mulVec_mulVec,f1_d3_anti,Matrix.neg_mulVec,Matrix.mulVec_mulVec]
abbrev plusSeed:=signSpace f1Real 1
theorem seed_parameter_dimension:Module.finrank ℝ plusSeed=8:=by
 have H:=half_dimension f1Real d3Real f1Real_sq d3Real_sq f1d3_exchange
 have K:=LinearEquiv.finrank_eq (swapSigns f1Real d3Real d3Real_sq f1d3_exchange)
 rw [K,MWfixed_real_dim] at H
 change Module.finrank ℝ plusSeed+Module.finrank ℝ plusSeed=16 at H
 omega
lemma f1_seed_eq(u:plusSeed):f1J *ᵥ u.val.val=u.val.val:=by
 have H:= (pos_mem f1Real u.val).mp u.property
 exact congrArg Subtype.val H

def seed16(u:plusSeed):V16:=MWjoin (u.val,-d3MW u.val)
def seed32(u:plusSeed):V32:=left (seed16 u)
lemma seed16_f1(u:plusSeed):f1Q (seed16 u)=seed16 u:=by
 unfold f1Q seed16
 rw [MWjoin_conj,Matrix.mulVec_sub,Matrix.mulVec_smul,f1_seed_eq]
 unfold MWjoin
 change u.val.val-Complex.I • (f1J *ᵥ -(d3CliffVolume16 *ᵥ u.val.val))=
   u.val.val+Complex.I • (-(d3CliffVolume16 *ᵥ u.val.val))
 rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,f1_d3_anti,Matrix.neg_mulVec,neg_neg,←Matrix.mulVec_mulVec,f1_seed_eq]
 module
lemma seed16_D3J(u:plusSeed):d3CliffVolume16 *ᵥ seed16 u=Complex.I • seed16 u:=by
 unfold seed16 MWjoin
 change d3CliffVolume16 *ᵥ (u.val.val+Complex.I • (-(d3CliffVolume16 *ᵥ u.val.val)))=
   Complex.I • (u.val.val+Complex.I • (-(d3CliffVolume16 *ᵥ u.val.val)))
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_neg,Matrix.mulVec_mulVec,d3Cliff_square,Matrix.neg_mulVec,Matrix.one_mulVec,neg_neg]
 simp only [smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
 module
lemma J_eq_actual:J=(-Complex.I) • evenA rGamma:=by
 have H:J=d3vol 1 1:=by
  unfold J d3vol d3gamma
  simp only [div_self (one_ne_zero: (1:ℝ)≠0),Complex.ofReal_one,one_smul]
  change (GALower 0*GA 1)*(GA 2*GA 3)=GALower 0*GALower 1*GALower 2*GALower 3
  rw [show GALower 1=GA 1 by simp [GALower,η],
   show GALower 2=GA 2 by simp [GALower,η],show GALower 3=GA 3 by simp [GALower,η]]
  noncomm_ring
 rw [H,d3_word,gLower_word,evenA_smul_general]
 norm_num
lemma J_left(v:V16):J *ᵥ left v=left (d3CliffVolume16 *ᵥ v):=by
 rw [J_eq_actual]
 ext p;rcases p with p|p <;>
  simp [d3CliffVolume16,evenA,left,Matrix.smul_mulVec,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
lemma TR_actual:TR=f1normalized 1 1:=by
 rw [f1_normalized (by norm_num:0<(1:ℝ)) (by norm_num:0<(1:ℝ))]
 change GALower 0*GA 4=evenA (gLower 0*rGamma)
 rw [GALower_odd,GA,aa]
 rfl
theorem seed32_three_constraints(u:plusSeed):
 chirality *ᵥ seed32 u=seed32 u ∧
 J *ᵥ seed32 u=Complex.I • seed32 u ∧
 TR *ᵥ majoranaC (seed32 u)=seed32 u:=by
 unfold seed32
 constructor
 · ext p;rcases p with p|p<;>simp [left,chirality,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
 constructor
 · rw [J_left,seed16_D3J,left_smul]
 · rw [TR_actual,←f1κ,f1_κ_positive (by norm_num:0<(1:ℝ)) (by norm_num:0<(1:ℝ)),seed16_f1]
theorem seed32_injective:Function.Injective seed32:=by
 intro u v E
 have H:=left_inj_real E
 change MWjoin (u.val,-d3MW u.val)=MWjoin (v.val,-d3MW v.val) at H
 exact Subtype.ext (congrArg Prod.fst (MajoranaWeylDecomp.symm.injective H))
#print axioms seed_parameter_dimension
#print axioms seed32_three_constraints
#print axioms seed32_injective
end AdS5CFT4.SUSY.IIBSpin.Baryon
