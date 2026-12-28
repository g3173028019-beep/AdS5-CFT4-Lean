import AdS5CFT4.Moduli.TenS5SL3GaugeSource
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
lemma actual_push_transpose(A:BMat):signedPush Aᵀ=(signedPush A)ᵀ:=by
 ext i j;change bs (newLabel i)*A (newLabel j) (newLabel i)*bs (newLabel j)=bs (newLabel j)*A (newLabel j) (newLabel i)*bs (newLabel i);ring
lemma actual_push_one:signedPush (1:BMat)=1:=by apply actual_signedPull_injective;rw [actual_pull_push,actual_pull_one]
lemma actual_block_transpose(c:ℝ)(P Q:Mat3):(blockMat c P Q)ᵀ=blockMat c Pᵀ Qᵀ:=by
 ext n m;rw [Matrix.transpose_apply]
 cases n with
 | inl a=>cases m with
   | inl b =>
     by_cases h:a=b
     · subst b;simp [blockMat]
     · simp [blockMat,h,Ne.symm h]
   | inr b=>rfl
 | inr u=>cases m with
   | inl b=>rfl
   | inr v=>
     rcases u with ⟨i,p⟩;rcases v with ⟨j,q⟩
     by_cases h:i=j
     · subst j;by_cases hi:i<3 <;>simp [blockMat,atHalf,hi]
     · simp [blockMat,h,Ne.symm h]
/-- Actual original 27 Gram positivity. Standard finite real SPD
spectral (or Cholesky) theorem is named input giving invertible R,S
with P=RᵀR and Q=SᵀS. No positivity of a 27 matrix presumed. -/
theorem actual_SL3_gram_pos(P Q R S Ri Si:Mat3)(hP:Rᵀ*R=P)(hQ:Sᵀ*S=Q)(hR:Ri*R=1)(hS:Si*S=1):(sectorUpper P Q).PosDef:=by
 let A:=signedPush (blockMat 1 R S)
 let B:=signedPush (blockMat 1 Ri Si)
 have H:B*A=1:=by unfold A B;rw [actual_push_block_mul,hR,hS,one_mul,actual_block_one,actual_push_one]
 have I:Function.Injective A.mulVec:=by
   intro x y J
   have K:=congrArg (fun v=>B*ᵥv) J
   rw [Matrix.mulVec_mulVec,H,Matrix.one_mulVec,Matrix.mulVec_mulVec,H,Matrix.one_mulVec] at K
   exact K
 have G:Aᴴ*A=sectorUpper P Q:=by
   rw [Matrix.conjTranspose_eq_transpose_of_trivial]
   unfold A sectorUpper
   rw [←actual_push_transpose,actual_block_transpose,actual_push_block_mul,one_mul,hP,hQ]
 rw [←G];exact Matrix.PosDef.conjTranspose_mul_self A I
theorem actual_SL3_positive(P Q R S Ri Si:Mat3)(hP:Rᵀ*R=P)(hQ:Sᵀ*S=Q)(hR:Ri*R=1)(hS:Si*S=1):(sectorUpper P Q).PosDef∧(sectorLower P Q).PosDef:=by
 exact ⟨actual_SL3_gram_pos P Q R S Ri Si hP hQ hR hS,actual_SL3_gram_pos Q P S R Si Ri hQ hP hS hR⟩
#print axioms actual_block_transpose
#print axioms actual_SL3_gram_pos
#print axioms actual_SL3_positive
end AdS5CFT4.Moduli.ChiralSL3
