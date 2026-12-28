import AdS5CFT4.SUSY.RankWallOSpTheta
import AdS5CFT4.SUSY.SurfaceSuperBasis
import AdS5CFT4.SUSY.RankWallD5Angle
/-! Real bases for the two literal factors of the rank-wall
antilinear spinor condition. In this real twistor frame the
AdS Dirac form becomes iJ for the real symplectic 4×4 J,
while the normalized flavor form is positive identity.
The radial Q/S row split has been retained. Thus the even
real form can be Sp(4,R)×SO(4), not a guessed complex group.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.RankOSp
open IIBSpin IIBSpin.RankWall SchurKK

def J:TMat:=fromBlocks 0 (1:Bispinor) (-1:Bispinor) 0
def aPlus:Bispinor:=(1/2:ℂ) • !![1,Complex.I;-1,Complex.I]
def aMinus:Bispinor:=(1/2:ℂ) • !![Complex.I,-1;-Complex.I,-1]
def aBasis:M:=fromBlocks aPlus aMinus (Complex.I • aPlus) ((-Complex.I) • aMinus)
lemma aBasis_gram:aBasisᴴ*aBasis=1:=by
 ext i j;rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [aBasis,aPlus,aMinus,Matrix.conjTranspose_apply,Matrix.mul_apply,Fintype.sum_sum_type,
   Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I,Complex.star_def] <;>
 ring_nf <;>norm_num [pow_two,Complex.I_mul_I,Surface.star_two] <;> ring
lemma aBasis_form:aBasisᴴ*diracH*aBasis=Complex.I • J:=by
 ext i j;rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [aBasis,aPlus,aMinus,diracH,Γ,radial,J,Matrix.conjTranspose_apply,Matrix.mul_apply,Fintype.sum_sum_type,
   Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I,Complex.star_def] <;>
 ring_nf <;>norm_num [pow_two,Complex.I_mul_I,Surface.star_two] <;> ring
lemma aBasis_radial:rGamma*aBasis=aBasis*Surface.radSign:=by
 rw [Surface.radSign]
 ext i j;rw [Matrix.mul_diagonal]
 rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [aBasis,aPlus,aMinus,rGamma,rid,ga,scaleA,Γ,fourth,Matrix.mul_apply,Fintype.sum_sum_type,
   Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I] <;>
 ring_nf <;>norm_num [pow_two,Complex.I_mul_I]
lemma aBasis_real:aTheta*mbar aBasis=aBasis:=by
 ext i j;rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [aTheta,aBasis,aPlus,aMinus,mbar,Matrix.map_apply,ga,scaleA,Γ,off,sig,pauli,
  Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I,Complex.star_def] <;>
 ring_nf <;>norm_num [pow_two,Complex.I_mul_I,Surface.star_two] <;> ring

def symp2:Bispinor:=!![0,1;-1,0]
def sRaw:M:=fromBlocks 1 (Complex.I • (1:Bispinor)) (-symp2) (Complex.I • symp2)
def flavorIx:F4→SchurKK.Spin:=![Sum.inl 0,Sum.inl 1,Sum.inr 0,Sum.inr 1]
def sRawF:Matrix SchurKK.Spin F4 ℂ:=fun i j=>sRaw i (flavorIx j)
def sBasis:Matrix SchurKK.Spin F4 ℂ:=angleCoeff • sRawF
lemma sRawF_gram:sRawFᴴ*sRawF=(2:ℂ) • (1:FMat):=by
 ext i j
 simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply]
 fin_cases i <;>fin_cases j <;>
 norm_num [sRawF,sRaw,flavorIx,symp2,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,
   Complex.I_mul_I,Complex.star_def] <;>ring_nf <;>norm_num [pow_two,Complex.I_mul_I]
lemma sRawF_real:sTheta*mbar sRawF=sRawF:=by
 have T:τ 1=Complex.I • (Γ 0*Γ 2):=τ_cast 1
 rw [sTheta,T]
 ext i j
 simp only [Matrix.mul_apply,Matrix.smul_apply]
 rcases i with i|i <;>fin_cases i <;>fin_cases j <;>
 norm_num [mbar,Matrix.map_apply,sRawF,sRaw,flavorIx,symp2,Γ,radial,off,sig,pauli,
  Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I,Complex.star_def] <;>
 ring_nf <;>norm_num [pow_two,Complex.I_mul_I]
lemma angleCoeff_real:star angleCoeff=angleCoeff:=by simp [angleCoeff]
lemma sBasis_gram:sBasisᴴ*sBasis=1:=by
 rw [sBasis,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,angleCoeff_real,
   angleCoeff_sq,sRawF_gram,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]
lemma sBasis_real:sTheta*mbar sBasis=sBasis:=by
 rw [sBasis,mbar_smul,angleCoeff_real,Matrix.mul_smul,sRawF_real]

#print axioms aBasis_form
#print axioms aBasis_radial
#print axioms aBasis_real
#print axioms sBasis_gram
#print axioms sBasis_real
end AdS5CFT4.SUSY.Super.RankOSp
