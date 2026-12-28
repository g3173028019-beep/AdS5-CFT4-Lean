import AdS5CFT4.Protected.BKSCommWitnessIntProbe
import AdS5CFT4.Protected.BKSCommWitnessGradients
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
def ncTW{M:Type*}[AddCommGroup M](w:List (Fin 2)→M):M:=3•w [0,1,0,0]-w [1,0,0,0]-3•w [0,0,1,0]+w [0,0,0,1]
def ncFX{M:Type*}[AddCommGroup M](w:List (Fin 2)→M):M:=6•w [0,1,0,0,1]-4•w [1,0,0,0,1]-4•w [0,0,1,0,1]+w [0,0,0,1,1]-4•w [1,0,1,0,0]+w [1,1,0,0,0]+6•w [1,0,0,1,0]-4•w [0,1,0,1,0]+w [0,0,1,1,0]+w [0,1,1,0,0]
def ncFY{M:Type*}[AddCommGroup M](w:List (Fin 2)→M):M:=4•w [0,1,0,0,0]-w [1,0,0,0,0]-6•w [0,0,1,0,0]+4•w [0,0,0,1,0]-w [0,0,0,0,1]
def ncRingBr{R:Type*}[Ring R](x y:R):R:=x*y-y*x
def ncRingCX{R:Type*}[Ring R](x y:R):R:=ncRingBr (ncRingBr x y) x
def ncRingT{R:Type*}[Ring R](x y:R):R:=ncRingBr (ncRingCX x y) x
def ncRingWord{R:Type*}[Ring R](x y:R):List (Fin 2)→R
 | []=>1
 | b::w => (if b=0 then x else y)*ncRingWord x y w
lemma ncRingT_words{R:Type*}[Ring R](x y:R):ncRingT x y=ncTW (ncRingWord x y):=by
 simp only [ncRingT,ncRingCX,ncRingBr,ncTW,ncRingWord,if_true,if_neg (show (1:Fin 2)≠0 by decide),mul_one,nsmul_eq_mul];noncomm_ring <;> simp only [←nsmul_eq_mul] <;> abel
lemma ncRingFX_words{R:Type*}[Ring R](x y:R):ncRingBr (ncRingT x y) y+ncRingBr (ncRingCX x y) (ncRingBr x y)=ncFX (ncRingWord x y):=by
 simp only [ncRingT,ncRingCX,ncRingBr,ncFX,ncRingWord,if_true,if_neg (show (1:Fin 2)≠0 by decide),mul_one,nsmul_eq_mul];noncomm_ring <;> simp only [←nsmul_eq_mul] <;> abel
lemma ncRingFY_words{R:Type*}[Ring R](x y:R):ncRingBr (ncRingT x y) x=ncFY (ncRingWord x y):=by
 simp only [ncRingT,ncRingCX,ncRingBr,ncFY,ncRingWord,if_true,if_neg (show (1:Fin 2)≠0 by decide),mul_one,nsmul_eq_mul];noncomm_ring <;> simp only [←nsmul_eq_mul] <;> abel
lemma ncRingWord_eq:ncRingWord (ncX N) (ncY N)=ncWord N:=by
 funext w;induction w with
 |nil=>rfl
 |cons b w ih=>rw [ncRingWord,ncWord_cons,ih];fin_cases b <;>rfl
lemma ncT_words:ncT N=ncTW (ncWord N):=by
 have H:=ncRingT_words (ncX N) (ncY N);rw [ncRingWord_eq] at H
 simpa only [ncRingT,ncRingCX,ncRingBr,ncT,ncCX,ncC,br] using H
lemma ncFX_words:br (ncT N) (ncY N)+br (ncCX N) (ncC N)=ncFX (ncWord N):=by
 have H:=ncRingFX_words (ncX N) (ncY N);rw [ncRingWord_eq] at H
 simpa only [ncRingT,ncRingCX,ncRingBr,ncT,ncCX,ncC,br] using H
lemma ncFY_words:br (ncT N) (ncX N)=ncFY (ncWord N):=by
 have H:=ncRingFY_words (ncX N) (ncY N);rw [ncRingWord_eq] at H
 simpa only [ncRingT,ncRingCX,ncRingBr,ncT,ncCX,ncC,br] using H
lemma ncLeft_TTest(a:Fin 2):ncMatMap (ncLeft a (ncT 3))=ncIntMap (ncTW (ncIntLeft a 1)):=by rw [ncT_words];simp only [ncTW,map_add,map_sub,map_nsmul,actual_ncInt_left]
lemma ncRight_TTest(a:Fin 2):ncMatMap (ncRight a (ncT 3))=ncIntMap (ncTW (ncIntRight a 1)):=by rw [ncT_words];simp only [ncTW,map_add,map_sub,map_nsmul,actual_ncInt_right]
lemma ncLeft_FXTest(a:Fin 2):ncMatMap (ncLeft a (ncFX (ncWord 3)))=ncIntMap (ncFX (ncIntLeft a 1)):=by simp only [ncFX,map_add,map_sub,map_nsmul,actual_ncInt_left]
lemma ncLeft_FYTest(a:Fin 2):ncMatMap (ncLeft a (ncFY (ncWord 3)))=ncIntMap (ncFY (ncIntLeft a 1)):=by simp only [ncFY,map_add,map_sub,map_nsmul,actual_ncInt_left]
theorem actual_ncInt_VTX:ncMatMap (ncRight 0 (ncT 3)-ncLeft 0 (ncT 3))=ncIntMap ((-46:ℤ)•ncIntY):=by
 rw [map_sub,ncRight_TTest,ncLeft_TTest,←map_sub]
 apply congrArg ncIntMap;decide
theorem actual_ncInt_VTY:ncMatMap (ncRight 1 (ncT 3)-ncLeft 1 (ncT 3))=ncIntMap ((18:ℤ)•ncIntX):=by
 rw [map_sub,ncRight_TTest,ncLeft_TTest,←map_sub]
 apply congrArg ncIntMap;decide
theorem actual_ncInt_Rlow:ncMatMap (bksLowRead 0 1 (ncR 3))=ncIntMap ((110:ℕ)•br ncIntX ncIntY):=by
 simp only [actual_nc_low,ncGrad_RY,ncGrad_RX,ncFY_words,ncFX_words,neg_smul,map_neg,map_smul,two_smul,map_sub,map_add,ncLeft_FYTest,ncLeft_FXTest]
 calc
  _=ncIntMap (-(ncFY (ncIntLeft 0 1)+ncFY (ncIntLeft 0 1))-(ncFX (ncIntLeft 1 1)+ncFX (ncIntLeft 1 1))):=by simp only [map_neg,map_add,map_sub]
  _=_:=by apply congrArg ncIntMap;decide
#print axioms actual_ncInt_VTX
#print axioms actual_ncInt_VTY
#print axioms actual_ncInt_Rlow
end AdS5CFT4.Protected.TwoLoopBPS
