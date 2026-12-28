import AdS5CFT4.SUSY.MWFierzTrilinear
import AdS5CFT4.SUSY.ClassicalSYMFermionProbe

/-! Lift the verified chiral trilinear Fierz relation back to the
actual original 32-component Lorentz MW gammas and bilinears
used in ClassicalSYM.deltaGauge. The charge-conjugation matrix
has its previously independently checked inverse. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWFierz
open IIBSpin ClassicalSYM

lemma Cg_lower(i:I10)(a b:S16):(chargeC*g10 i) (.inr a) (.inl b)=0:=by
 rw [charge_blocks]
 rcases i with i|i
 · change (fromBlocks 0 cLeft (-cLeft) 0*oddA (ga i)) (.inr a) (.inl b)=0
   simp [oddA,Matrix.fromBlocks_multiply]
 · change (fromBlocks 0 cLeft (-cLeft) 0*oddS (τ i)) (.inr a) (.inl b)=0
   simp [oddS,Matrix.fromBlocks_multiply]
lemma Cg_left(i:I10)(v:CV):(chargeC*g10 i)*ᵥ left v=left (readMat i*ᵥ v):=by
 funext a;rcases a with a|a
 · simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,left,readMat,read]
 · simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,left,Cg_lower]
lemma vector_left(i:I10)(u v:CV):vectorBil (left u) (left v) i=cbil i u v:=by
 unfold vectorBil bil cbil
 rw [Cg_left]
 simp [dotProduct,Fintype.sum_sum_type,left]

def leftMap:CV→ₗ[ℂ]V32 where
 toFun:=left
 map_add':=left_add
 map_smul':=left_smul
lemma left_zero:left (0:CV)=0:=leftMap.map_zero

def fullTri(u v w:V32):V32:=∑i:I10,sig10 i •
 (vectorBil v w i • (g10 i*ᵥ u)+vectorBil u w i • (g10 i*ᵥ v)+vectorBil u v i • (g10 i*ᵥ w))
lemma C_fullTri(u v w:CV):chargeC*ᵥ fullTri (left u) (left v) (left w)=left (tri u v w):=by
 unfold fullTri tri
 simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_mulVec,Cg_left,vector_left]
 change _=leftMap _
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw [map_smul,map_add,map_add,map_smul,map_smul,map_smul]
 rfl

theorem full_Fierz_left(u v w:CV):fullTri (left u) (left v) (left w)=0:=by
 have H:=C_fullTri u v w
 rw [actual_chiral_trilinear,left_zero] at H
 have E:=congrArg (fun x:V32=>chargeC*ᵥ x) H
 rwa [Matrix.mulVec_mulVec,chargeC_square,Matrix.one_mulVec,Matrix.mulVec_zero] at E

theorem full_Fierz {u v w:V32}(hu:chirality*ᵥ u=u)(hv:chirality*ᵥ v=v)(hw:chirality*ᵥ w=w):fullTri u v w=0:=by
 rw [positive_chiral_left u hu,positive_chiral_left v hv,positive_chiral_left w hw]
 exact full_Fierz_left _ _ _

#print axioms Cg_left
#print axioms full_Fierz
end AdS5CFT4.SUSY.MWFierz
