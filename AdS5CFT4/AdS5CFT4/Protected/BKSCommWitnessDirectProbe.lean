import AdS5CFT4.Protected.BKSCommWitnessProbeFields
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D4)
open scoped Classical BigOperators
variable {N:ℕ}
def ncV(a:Fin 2):Mat N (Poly 2 N)→ₗ[ℂ]Mat N (Poly 2 N):=ncRight a-ncLeft a
lemma ncV_apply(a:Fin 2)(M:Mat N (Poly 2 N)):ncV a M=ncRight a M-ncLeft a M:=rfl
lemma ncV_smulPoly(a:Fin 2)(F:Poly 2 N)(M:Mat N (Poly 2 N)):ncV a (F•M)=F•ncV a M+br M (ncGrad a F):=by
 rw [ncV_apply,ncRight_smulPoly,ncLeft_smulPoly,ncV_apply,smul_sub];unfold br;abel
lemma ncV_CX(hN:0<N):ncV 0 (ncC N)=(-2*(N:Poly 2 N))•S 1:=by
 rw [ncC_center]
 apply Matrix.ext;intro i j
 change (∑k:Fin N,pderiv (0,(j,k)) (invComm N i k))-(∑k:Fin N,pderiv (0,(k,i)) (invComm N k j))= -2*(N:Poly 2 N)*S (N:=N) (1:Fin 2) i j
 rw [←sum_sub_distrib];exact actual_inv_comm_divX hN i j
lemma ncV_CY(hN:0<N):ncV 1 (ncC N)=(2*(N:Poly 2 N))•S 0:=by
 rw [ncC_center]
 apply Matrix.ext;intro i j
 change (∑k:Fin N,pderiv (1,(j,k)) (invComm N i k))-(∑k:Fin N,pderiv (1,(k,i)) (invComm N k j))=2*(N:Poly 2 N)*S (N:=N) (0:Fin 2) i j
 rw [←sum_sub_distrib];exact actual_inv_comm_divY hN i j
lemma ncV_ACX(hN:0<N):ncV 0 (ncA N•ncC N)=ncA N•((-2*(N:Poly 2 N))•S 1)+(2:ℂ)•ncCX N:=by
 rw [ncV_smulPoly,ncV_CX hN,ncGrad_AX hN,nc_br_smulC_right,bks_br_center_right];rfl
lemma ncV_ACY(hN:0<N):ncV 1 (ncA N•ncC N)=ncA N•((2*(N:Poly 2 N))•S 0):=by
 rw [ncV_smulPoly,ncV_CY hN,ncGrad_AY hN];simp [br]
lemma ncDirect_AK_raw(hN:0<N)(a:Fin 2):directMatrix 0 1 a (ncA N*ncK N)=(-6*(N:ℂ))•ncV a (ncA N•ncC N)-(4:ℂ)•ncV a (ncT N):=by
 rw [actual_nc_direct]
 change ncV a (bksLowRead 0 1 (ncA N*ncK N))=_
 rw [actual_ncLow_AK hN,map_sub, map_smul (ncV a) (-6*(N:ℂ)) (ncA N•ncC N), map_smul (ncV a) (4:ℂ) (ncT N)]
lemma ncEval_VACX:ncMatMap (ncV 0 (ncA 3•ncC 3))=ncIntMap ((-20:ℤ)•ncIntY):=by
 calc
  _=ncIntMap ((-12:ℤ)•ncIntY+(2:ℤ)•ncICX):=by
    rw [ncV_ACX (by decide)]
    simp only [map_add,ncMat_smul,ncMat_smulC,ncEval_A,ncMat_centerY,ncMat_CX,ncInt_smul,smul_smul,map_mul,map_neg,map_natCast,map_ofNat]
    norm_num
  _=_:=by apply congrArg ncIntMap;decide
lemma ncEval_VACY:ncMatMap (ncV 1 (ncA 3•ncC 3))=ncIntMap ((12:ℤ)•ncIntX):=by
 rw [ncV_ACY (by decide)]
 simp only [ncMat_smul,ncEval_A,ncMat_centerX,ncInt_smul,smul_smul,map_mul,map_natCast,map_ofNat]
 norm_num
lemma ncEval_directX:ncMatMap (directMatrix 0 1 0 (ncA 3*ncK 3))=ncIntMap ((544:ℤ)•ncIntY):=by
 rw [ncDirect_AK_raw (by decide),map_sub,ncMat_smulC,ncMat_smulC,ncEval_VACX,ncV_apply 0 (ncT 3),actual_ncInt_VTX]
 simp only [ncInt_smul,smul_smul,←sub_smul];norm_num
lemma ncEval_directY:ncMatMap (directMatrix 0 1 1 (ncA 3*ncK 3))=ncIntMap ((-288:ℤ)•ncIntX):=by
 rw [ncDirect_AK_raw (by decide),map_sub,ncMat_smulC,ncMat_smulC,ncEval_VACY,ncV_apply 1 (ncT 3),actual_ncInt_VTY]
 simp only [ncInt_smul,smul_smul,←sub_smul];norm_num
theorem actual_ncEval_D4AK:ncEvalHom (D4 (ncA 3*ncK 3))=13312:=by
 rw [actual_BKS_D4_gauss_direct _ actual_ncAK_gauss,actual_directMatrix_read,actual_directMatrix_read]
 change ncEvalHom (-2*(trace (invCubic 3 0*directMatrix 0 1 0 (ncA 3*ncK 3))+trace (invCubic 3 1*directMatrix 0 1 1 (ncA 3*ncK 3))))=_
 rw [←ncCX_center,←ncCY_center,map_mul,map_add,ncMat_trace,ncMat_trace,map_mul,map_mul,ncMat_CX,ncMat_CY,ncEval_directX,ncEval_directY,←map_mul,←ncInt_trace,←map_mul,←ncInt_trace]
 rw [show ncEvalHom (-2:Poly 2 3)= -2 by rw [map_neg,map_ofNat]]
 rw [show trace (ncICX*((544:ℤ)•ncIntY))= -4352 by decide,show trace (ncICY*((-288:ℤ)•ncIntX))= -2304 by decide]
 norm_num
#print axioms ncV_CX
#print axioms ncDirect_AK_raw
#print axioms actual_ncEval_D4AK
end AdS5CFT4.Protected.TwoLoopBPS
