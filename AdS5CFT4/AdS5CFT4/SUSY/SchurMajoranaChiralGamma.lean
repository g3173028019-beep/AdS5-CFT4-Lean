import AdS5CFT4.SUSY.SchurIIBMajoranaSpinor
import AdS5CFT4.SUSY.SchurD3KappaParallel
/-! Explicit block sign of the actual IIB real structure: the
opposite chirality block of B is minus its positive block. Thus
C16 anticommutes the effective 4x4 AdS Clifford factors used in
the positive-chiral flux KSE, while full 10d C commutes Γ. These are
different statements and important for the real fundamental-string
κ operation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin

def bLeft:M16:=
 aK (ga 0*ga 2)*((-Complex.I) • (aK (ga 4)*sK (τ 1)))*sK (τ 3*τ 4)
theorem majorana_blocks:majoranaB=fromBlocks bLeft 0 0 (-bLeft):=by
 unfold majoranaB B1 B2 B3 gPair g10
 simp only [Sum.elim_inl,Sum.elim_inr,GA,GS,aa,ss]
 unfold evenA evenS oddA oddS bLeft
 simp only [Matrix.fromBlocks_multiply,zero_mul,mul_zero,add_zero,zero_add,
   smul_mul_assoc,mul_smul_comm,neg_smul,neg_mul,mul_neg]
 simp only [smul_zero,neg_zero,zero_add,add_zero,zero_mul,neg_mul,neg_neg,smul_mul_assoc]
lemma majorana16_block(v:V16):majorana16 v=bLeft *ᵥ conjV v:=by
 ext i
 simp [majorana16,majoranaC,majorana_blocks,conjV,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
theorem majorana_right(v:V16):majoranaC (right v)= -right (majorana16 v):=by
 rw [majorana16_block]
 ext p;rcases p with p|p<;>
 simp [majoranaC,majorana_blocks,conjV,right,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
  Matrix.neg_apply,Pi.neg_apply,neg_mul,←Finset.sum_neg_distrib]
lemma oddA_left_vec(A:M)(v:V16):oddA A *ᵥ left v=right (aK A *ᵥ v):=by
 ext p;rcases p with p|p<;>
 simp [oddA,left,right,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
theorem majorana_chiral_adS_anti(i:Fin 5)(v:V16):
 majorana16 (aK (ga i) *ᵥ v)= -(aK (ga i) *ᵥ majorana16 v):=by
 have E:=Majorana_Clifford (Sum.inl i) (left v)
 change majoranaC (oddA (ga i) *ᵥ left v)=oddA (ga i) *ᵥ majoranaC (left v) at E
 rw [oddA_left_vec,majorana_right,majorana_left,oddA_left_vec] at E
 ext j
 have H:=congrFun E (Sum.inr j)
 change -majorana16 (aK (ga i) *ᵥ v) j=(aK (ga i) *ᵥ majorana16 v) j at H
 have K:=congrArg Neg.neg H
 simpa only [neg_neg,Pi.neg_apply] using K
theorem majorana_chiral_lower_anti(i:Fin 5)(v:V16):
 majorana16 (aK (gLower i) *ᵥ v)= -(aK (gLower i) *ᵥ majorana16 v):=by
 unfold gLower
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),aK_smul,Matrix.smul_mulVec,majorana16_smul]
 have E:star (algebraMap ℝ ℂ (η i))=algebraMap ℝ ℂ (η i):=by
  change star (η i:ℂ)=(η i:ℂ);simp
 rw [E,majorana_chiral_adS_anti,smul_neg]
#print axioms majorana_blocks
#print axioms majorana_right
#print axioms majorana_chiral_lower_anti
end AdS5CFT4.SUSY.IIBSpin
