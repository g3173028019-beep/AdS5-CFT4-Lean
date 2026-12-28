import AdS5CFT4.SUSY.RankHardFundamental
import AdS5CFT4.Perturbative.DefectEasyMass
/-! Actual rectangular colour blocks of the same full hard
operator. Each upper column is the fundamental Nahm matrix
representation; lower rows are its conjugate dual, related
by the explicit epsilon/adjoint doublet map, not duplicated
independent physical Hermitian degrees. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Matrix Complex BigOperators
open AdS5CFT4.Localization.RankJumpNahm (M E F Z adj adjF hermitianZ)
open AdS5CFT4.Perturbative.DefectEasy (Upper Lower off block bracket bracket_block)
def FMass(k:ℕ):FM k:=(ell k*(ell k+1))•1-(2:ℂ)•FD k
theorem high_fund_mass(k:ℕ)(K:0<k):
 FMass k*HP k=(ell k*(ell k-1))•HP k:=by
 unfold FMass
 rw [sub_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,high_dot k K,smul_smul]
 module
theorem low_fund_mass(k:ℕ)(K:0<k):
 FMass k*LP k=((ell k+1)*(ell k+2))•LP k:=by
 unfold FMass
 rw [sub_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,low_dot k K,smul_smul]
 module
theorem projectors_complete(k:ℕ):HP k+LP k=1:=by unfold LP;abel
theorem projectors_disjoint(k:ℕ)(K:0<k):HP k*LP k=0:=by
 unfold LP
 rw [mul_sub,mul_one,high_idem k K,sub_self]
def colPair{k n:ℕ}(A B:Upper k n)(j:Fin n):Fin k⊕Fin k→ℂ:=
 Sum.elim (fun i=>A i j) (fun i=>B i j)
def upDot{k n:ℕ}(A B:Upper k n):Upper k n×Upper k n:=
 (Z k*A+F k*B,E k*A-Z k*B)
theorem true_column(k n:ℕ)(A B:Upper k n)(j:Fin n):
 FD k *ᵥ colPair A B j=colPair (upDot A B).1 (upDot A B).2 j:=by
 ext i
 rcases i with a|a
 · simp [FD,colPair,upDot,Matrix.mulVec,Matrix.mul_apply,dotProduct,Fintype.sum_sum_type]
 · simp [FD,colPair,upDot,Matrix.mulVec,Matrix.mul_apply,dotProduct,Fintype.sum_sum_type,
     Finset.sum_neg_distrib,Matrix.neg_apply,sub_eq_add_neg]
def lowDot{k n:ℕ}(A B:Lower k n):Lower k n×Lower k n:=
 (-A*Z k-B*F k,-A*E k+B*Z k)
def dual{k n:ℕ}(v:Upper k n×Upper k n):Lower k n×Lower k n:=(-v.2ᴴ,v.1ᴴ)
def undual{k n:ℕ}(v:Lower k n×Lower k n):Upper k n×Upper k n:=(v.2ᴴ,-v.1ᴴ)
theorem dual_inverse{k n:ℕ}(v:Upper k n×Upper k n):undual (dual v)=v:=by
 exact Prod.ext (by simp [dual,undual]) (by simp [dual,undual])
theorem dual_onto{k n:ℕ}(v:Lower k n×Lower k n):dual (undual v)=v:=by
 exact Prod.ext (by simp [dual,undual]) (by simp [dual,undual])
theorem true_dual(k n:ℕ)(A B:Upper k n):
 lowDot (dual (A,B)).1 (dual (A,B)).2=dual (upDot A B):=by
 apply Prod.ext <;> simp [dual,lowDot,upDot,conjTranspose_add,conjTranspose_sub,
   conjTranspose_mul,adj,adjF,(hermitianZ k).eq,Matrix.neg_mul] <;>abel
theorem actual_color_block(k n:ℕ)(T:M k)(A:Upper k n)(B:Lower k n):
 bracket (block k n T) (off k n A B)=off k n (T*A) (-B*T):=by
 rw [bracket_block,Matrix.neg_mul]
#print axioms high_fund_mass
#print axioms low_fund_mass
#print axioms true_column
#print axioms true_dual
#print axioms actual_color_block
end AdS5CFT4.SUSY.RankHard
