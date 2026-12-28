import AdS5CFT4.SUSY.RankHardSpinDot
import AdS5CFT4.Localization.RankJumpNahm
import Mathlib.LinearAlgebra.Trace
/-! Actual k-dimensional Nahm spin-(k−1)/2 representation on each
upper rectangular colour column, tensored with one physical
flavour doublet. Complementary genuine matrix projectors and
their traces give multiplicities k+1,k−1, including k=1. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Matrix Complex Module
open AdS5CFT4.Localization.RankJumpNahm (M E F Z EF ZE ZF casimir transverse)
abbrev FM(k:ℕ):=Matrix (Fin k⊕Fin k) (Fin k⊕Fin k) ℂ
def ell(k:ℕ):ℂ:=((k:ℂ)-1)/2
def FD(k:ℕ):FM k:=fromBlocks (Z k) (F k) (E k) (-Z k)
lemma orbital_color(k:ℕ):
 Z k*Z k+F k*E k+Z k=(ell k*(ell k+1))•(1:M k):=by
 have H:=casimir (k:=k)
 rw [transverse] at H
 have J:=EF (k:=k)
 change E k*F k-F k*E k=(2:ℂ)•Z k at J
 have R:E k*F k=F k*E k+(2:ℂ)•Z k:=(sub_eq_iff_eq_add.mp J).trans (add_comm _ _)
 rw [R] at H
 unfold ell
 calc
  _=(1/2:ℂ)•(F k*E k+(2:ℂ)•Z k+F k*E k)+Z k*Z k:=by module
  _=(((k:ℂ)^2-1)/4)•(1:M k):=H
  _=_:=by congr 1;ring
theorem genuine_square(k:ℕ):FD k*FD k+FD k=(ell k*(ell k+1))•(1:FM k):=by
 have A:=orbital_color k
 have H:=ZE (k:=k)
 have J:=ZF (k:=k)
 have W:=EF (k:=k)
 change Z k*E k-E k*Z k=E k at H
 change Z k*F k-F k*Z k= -F k at J
 change E k*F k-F k*E k=(2:ℂ)•Z k at W
 have B:Z k*F k+F k*(-Z k)+F k=0:=by rw [Matrix.mul_neg,←sub_eq_add_neg,J,neg_add_cancel]
 have C:E k*Z k+(-Z k)*E k+E k=0:=by
  rw [Matrix.neg_mul]
  calc _=-(Z k*E k-E k*Z k)+E k:=by abel
       _=0:=by rw [H,neg_add_cancel]
 have D:E k*F k+(-Z k)*(-Z k)+(-Z k)=(ell k*(ell k+1))•(1:M k):=by
  rw [show E k*F k=F k*E k+(2:ℂ)•Z k from (sub_eq_iff_eq_add.mp W).trans (add_comm _ _)]
  simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  rw [←A]
  module
 unfold FD
 rw [fromBlocks_multiply,fromBlocks_add,A,B,C,D]
 conv_rhs => rw [←Matrix.fromBlocks_one (l:=Fin k) (m:=Fin k), fromBlocks_smul, smul_zero]
theorem traceFD(k:ℕ):(FD k).trace=0:=by
 unfold FD
 rw [trace_fromBlocks,trace_neg,add_neg_cancel]
def HP(k:ℕ):FM k:=(k:ℂ)⁻¹ • (FD k+(ell k+1)•1)
def LP(k:ℕ):FM k:=1-HP k
lemma ell_rel(k:ℕ):(k:ℂ)=2*ell k+1:=by unfold ell;ring
lemma high_dot(k:ℕ)(K:0<k):FD k*HP k=ell k•HP k:=by
 unfold HP
 have H:FD k*FD k=(ell k*(ell k+1))•1-FD k:=by rw [←genuine_square];abel
 rw [Matrix.mul_smul,mul_add,H,Matrix.mul_smul,mul_one]
 simp only [smul_add,smul_sub,smul_smul]
 module
lemma low_dot(k:ℕ)(K:0<k):FD k*LP k=(-(ell k+1))•LP k:=by
 unfold LP
 rw [mul_sub,mul_one,high_dot k K]
 unfold HP
 simp only [smul_add,smul_sub,smul_smul]
 have N:(k:ℂ)≠0:=by exact_mod_cast (Nat.ne_of_gt K)
 match_scalars <;>field_simp [N] <;>rw [ell_rel] <;>ring
theorem high_idem(k:ℕ)(K:0<k):HP k*HP k=HP k:=by
 have P:((k:ℂ)⁻¹)*(ell k+(ell k+1))=1:=by
  rw [←show (k:ℂ)=ell k+(ell k+1) by rw [ell_rel];ring,inv_mul_cancel₀ (by exact_mod_cast Nat.ne_of_gt K)]
 nth_rewrite 1 [HP]
 rw [Matrix.smul_mul,add_mul,high_dot k K,Matrix.smul_mul,one_mul,
  ←add_smul,smul_smul,P,one_smul]
theorem low_idem(k:ℕ)(K:0<k):LP k*LP k=LP k:=by
 unfold LP
 rw [mul_sub,sub_mul,sub_mul,one_mul,mul_one,one_mul,high_idem k K]
 abel
lemma high_trace(k:ℕ)(K:0<k):(HP k).trace=(k:ℂ)+1:=by
 unfold HP
 rw [trace_smul,trace_add,traceFD,zero_add,trace_smul,trace_one]
 simp [Fintype.card_sum,Fintype.card_fin,ell,smul_eq_mul]
 field_simp [show (k:ℂ)≠0 by exact_mod_cast Nat.ne_of_gt K] <;>ring
lemma low_trace(k:ℕ)(K:0<k):(LP k).trace=(k:ℂ)-1:=by
 rw [LP,trace_sub,trace_one,high_trace k K]
 simp [Fintype.card_sum,Fintype.card_fin]
theorem high_dimension(k:ℕ)(K:0<k):
 (Module.finrank ℂ (LinearMap.range (HP k).mulVecLin):ℂ)=(k:ℂ)+1:=by
 have H:IsIdempotentElem (Matrix.toLinAlgEquiv' (HP k)):=by
  change _*_ =_
  rw [←map_mul,high_idem k K]
 have T:=((LinearMap.isProj_range_iff_isIdempotentElem _).mpr H).trace
 change LinearMap.trace ℂ _ (HP k).mulVecLin = (Module.finrank ℂ (LinearMap.range (HP k).mulVecLin):ℂ) at T
 rw [←T,Matrix.trace_mulVecLin_eq,high_trace k K]
theorem low_dimension(k:ℕ)(K:0<k):
 (Module.finrank ℂ (LinearMap.range (LP k).mulVecLin):ℂ)=(k:ℂ)-1:=by
 have H:IsIdempotentElem (Matrix.toLinAlgEquiv' (LP k)):=by
  change _*_ =_
  rw [←map_mul,low_idem k K]
 have T:=((LinearMap.isProj_range_iff_isIdempotentElem _).mpr H).trace
 change LinearMap.trace ℂ _ (LP k).mulVecLin = (Module.finrank ℂ (LinearMap.range (LP k).mulVecLin):ℂ) at T
 rw [←T,Matrix.trace_mulVecLin_eq,low_trace k K]
#print axioms genuine_square
#print axioms high_dot
#print axioms low_dot
#print axioms high_dimension
#print axioms low_dimension
end AdS5CFT4.SUSY.RankHard
