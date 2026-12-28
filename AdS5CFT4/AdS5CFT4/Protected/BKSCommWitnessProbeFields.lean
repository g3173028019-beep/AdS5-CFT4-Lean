import AdS5CFT4.Protected.BKSCommWitnessProductLow
import AdS5CFT4.Protected.BKSCommWitnessWordRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2)
open scoped Classical BigOperators
def ncIC:Mat 3 ℤ:=br ncIntX ncIntY
def ncICX:Mat 3 ℤ:=br ncIC ncIntX
def ncICY:Mat 3 ℤ:=br ncIC ncIntY
def ncIT:Mat 3 ℤ:=br ncICX ncIntX
lemma ncIntLetter_trace(a:Fin 2):trace (ncIntLetter a)=0:=by fin_cases a <;>decide
lemma ncMat_center(a:Fin 2):ncMatMap (S a)=ncIntMap (ncIntLetter a):=by
 have T:ncEvalHom (trace (Z (N:=3) a))=0:=by rw [ncMat_trace,ncMat_letter,←ncInt_trace,ncIntLetter_trace];norm_num
 rw [S,map_sub,ncMat_smul,map_mul,T,mul_zero,zero_smul,sub_zero,ncMat_letter]
lemma ncMat_smulC(c:ℂ)(A:Mat 3 (Poly 2 3)):ncMatMap (c•A)=c•ncMatMap A:=by
 apply Matrix.ext;intro i j
 change ncEvalHom (c•A i j)=c*ncEvalHom (A i j)
 rw [MvPolynomial.smul_eq_C_mul,map_mul];simp [ncEvalHom]
lemma ncMat_X:ncMatMap (ncX 3)=ncIntMap ncIntX:=by rw [ncX,ncMat_letter];rfl
lemma ncMat_Y:ncMatMap (ncY 3)=ncIntMap ncIntY:=by rw [ncY,ncMat_letter];rfl
lemma ncMat_C:ncMatMap (ncC 3)=ncIntMap ncIC:=by simp only [ncC,ncIC,br,map_mul,map_sub,ncMat_X,ncMat_Y]
lemma ncMat_CX:ncMatMap (ncCX 3)=ncIntMap ncICX:=by simp only [ncCX,ncICX,br,map_mul,map_sub,ncMat_C,ncMat_X]
lemma ncMat_CY:ncMatMap (ncCY 3)=ncIntMap ncICY:=by simp only [ncCY,ncICY,br,map_mul,map_sub,ncMat_C,ncMat_Y]
lemma ncMat_T:ncMatMap (ncT 3)=ncIntMap ncIT:=by simp only [ncT,ncIT,br,map_mul,map_sub,ncMat_CX,ncMat_X]
lemma ncEval_A:ncEvalHom (ncA 3)=2:=by
 rw [ncA, invCoord, Matrix.cons_val_zero]
 rw [ncMat_trace,map_mul,ncMat_center,←map_mul,←ncInt_trace]
 norm_num [show trace (ncIntLetter 0*ncIntLetter 0)=2 by decide]
lemma ncMat_centerX:ncMatMap (S (N:=3) (0:Fin 2))=ncIntMap ncIntX:=by rw [ncMat_center];rfl
lemma ncMat_centerY:ncMatMap (S (N:=3) (1:Fin 2))=ncIntMap ncIntY:=by rw [ncMat_center];rfl
lemma ncEval_lowAK:ncMatMap (bksLowRead 0 1 (ncA 3*ncK 3))=ncIntMap ((-36:ℤ)•ncIC-(4:ℤ)•ncIT):=by
 rw [actual_ncLow_AK (by decide)]
 simp only [map_sub,ncMat_smulC,ncMat_smul,ncEval_A,ncMat_C,ncMat_T,ncInt_smul,smul_smul]
 norm_num
theorem actual_ncEval_D2AK:ncEvalHom (D2 0 1 (ncA 3*ncK 3))= -832:=by
 rw [D2,actual_U2_lowRead]
 change ncEvalHom (-2*trace (invComm 3*bksLowRead 0 1 (ncA 3*ncK 3)))=_
 rw [←ncC_center,map_mul,ncMat_trace,map_mul,ncMat_C,ncEval_lowAK,←map_mul,←ncInt_trace]
 rw [show ncEvalHom (-2:Poly 2 3)= -2 by rw [map_neg,map_ofNat]]
 rw [show trace (ncIC*((-36:ℤ)•ncIC-(4:ℤ)•ncIT))=416 by decide];norm_num
theorem actual_ncEval_D2R:ncEvalHom (D2 0 1 (ncR 3))=1760:=by
 rw [D2,actual_U2_lowRead]
 change ncEvalHom (-2*trace (invComm 3*bksLowRead 0 1 (ncR 3)))=_
 rw [←ncC_center,map_mul,ncMat_trace,map_mul,ncMat_C,actual_ncInt_Rlow,←map_mul,←ncInt_trace]
 rw [show ncEvalHom (-2:Poly 2 3)= -2 by rw [map_neg,map_ofNat]]
 rw [show trace (ncIC*((110:ℕ)•br ncIntX ncIntY))= -880 by decide];norm_num
#print axioms ncMat_center
#print axioms ncEval_lowAK
#print axioms actual_ncEval_D2AK
#print axioms actual_ncEval_D2R
end AdS5CFT4.Protected.TwoLoopBPS
