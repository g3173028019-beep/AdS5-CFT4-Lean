import AdS5CFT4.SUSY.RankWallOSpEmbedding
import AdS5CFT4.SUSY.RankWallOSpSeed
/-! Ambient null twistor labels and physical rank-wall labels
refer to the same Clifford seed space: aBasis maps the real
symplectic frame, U maps it to the ambient null frame, and
aNull=aBasis U† has the canonical Hermitian form H. Hence an
embedded osp odd matrix U B has *exactly* the real physical
seed already derived from the actual finite-color gaugino
variation, not just the same number of states. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.Super.RankOSp
open IIBSpin IIBSpin.RankWall

def aNull:M:=aBasis*Uᴴ
lemma aNull_unit:aNullᴴ*aNull=1:=by
 rw [aNull,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
 calc
  _=U*(aBasisᴴ*aBasis)*Uᴴ:=by noncomm_ring
  _=_:=by rw [aBasis_gram,Matrix.mul_one,U_unit_right]
lemma null_form:aNullᴴ*diracH*aNull=H:=by
 rw [aNull,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
 calc
  _=U*(aBasisᴴ*diracH*aBasis)*Uᴴ:=by noncomm_ring
  _=U*(Complex.I • J)*Uᴴ:=by rw [aBasis_form]
  _=H:=by rw [←H_U,Matrix.mul_assoc,U_unit_right,Matrix.mul_one]
lemma null_to_real:aNull*U=aBasis:=by rw [aNull,Matrix.mul_assoc,U_unit,Matrix.mul_one]
def nullFrame:Matrix S16 OIndex ℂ:=sBasis ⊗ₖ aNull
def nullSeed(B:SpinFlavor):V16:=nullFrame *ᵥ oComponents B
lemma emb_components(B:SpinFlavor):
 oComponents (embB B)=((1:FMat) ⊗ₖ U) *ᵥ oComponents B:=by
 ext p;rcases p with ⟨j,i⟩
 simp [oComponents,embB,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,
   Fintype.sum_prod_type,Matrix.one_apply,ite_mul,Matrix.mul_apply]
theorem embedded_physical_seed(B:SpinFlavor):nullSeed (embB B)=ospSeed B:=by
 rw [nullSeed,emb_components,Matrix.mulVec_mulVec,nullFrame,←Matrix.mul_kronecker_mul,
   Matrix.mul_one,null_to_real,ospSeed,seedFrame]
theorem exact_rank_wall_ambient(v:V16):
 (∃a:WallMinus,∃p:WallPlus,v=MWjoin (a.val,p.val))↔
 ∃ B:realOdd,nullSeed (embB B.val)=v:=by
 simp_rw [embedded_physical_seed]
 exact actual_odd_exact v

#print axioms null_form
#print axioms embedded_physical_seed
#print axioms exact_rank_wall_ambient
end AdS5CFT4.SUSY.Super.RankOSp
