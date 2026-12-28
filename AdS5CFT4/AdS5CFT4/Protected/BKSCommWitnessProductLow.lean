import AdS5CFT4.Protected.BKSCommWitnessLowK
import AdS5CFT4.Protected.BKSCommWitnessSeed
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
set_option maxHeartbeats 600000
lemma ncK_seed:ncK N=ncSeedK N:=by unfold ncK ncSeedK;rw [ncC_center]
lemma ncR_seed:ncR N=ncSeedR N:=by unfold ncR ncSeedR;rw [ncCX_center]
lemma ncGrad_AX(hN:0<N):ncGrad 0 (ncA N)=(2:ℂ)•S (N:=N) (0:Fin 2):=by
 apply Matrix.ext;intro i j
 have H:=actual_inv_coord_cut (N:=N) hN (0:Fin 2) (0:Fin 2) (0:Fin 2) j i
 simpa only [ncGrad,ncA,invCoord,Matrix.cons_val_zero,δ,if_true,one_smul,Matrix.smul_apply,two_smul] using H
lemma ncGrad_AY(hN:0<N):ncGrad 1 (ncA N)=0:=by
 apply Matrix.ext;intro i j
 have H:=actual_inv_coord_cut (N:=N) hN (0:Fin 2) (0:Fin 2) (1:Fin 2) j i
 simpa only [ncGrad,ncA,invCoord,Matrix.cons_val_zero,δ,if_neg (by decide:(1:Fin 2)≠0),if_neg (by decide:(0:Fin 2)≠1),zero_smul,add_zero,Matrix.zero_apply] using H
lemma ncLeftY_gradA(hN:0<N):ncLeft 1 (ncGrad 0 (ncA N))=0:=by
 rw [ncGrad_AX hN,map_smul]
 have H:ncLeft (N:=N) 1 (S 0)=0:=by
   apply Matrix.ext;intro i j
   change (∑k:Fin N,pderiv (1,(k,i)) (S (N:=N) (0:Fin 2) k j))=0
   simp only [inv_dS_off 1 0 (by decide),sum_const_zero]
 rw [H,smul_zero]
lemma ncLow_AK_prod(hN:0<N):bksLowRead 0 1 (ncA N*ncK N)=ncA N•bksLowRead 0 1 (ncK N)+br (ncGrad 0 (ncA N)) (ncGrad 1 (ncK N)):=by
 rw [actual_nc_low,actual_nc_low,ncGrad_mul,ncGrad_mul,ncGrad_AY hN]
 simp only [smul_zero,zero_add,map_add,ncLeft_smulPoly,ncGrad_AY hN,ncLeftY_gradA hN,smul_zero,zero_mul,add_zero,zero_add]
 rw [smul_sub];unfold br;abel
lemma nc_br_smulC_left(c:ℂ)(A B:Mat N (Poly 2 N)):br (c•A) B=c•br A B:=by unfold br;rw [smul_mul_assoc,mul_smul_comm,smul_sub]
lemma nc_br_smulC_right(c:ℂ)(A B:Mat N (Poly 2 N)):br A (c•B)=c•br A B:=by unfold br;rw [mul_smul_comm,smul_mul_assoc,smul_sub]
lemma nc_br_X_CX:br (S (N:=N) (0:Fin 2)) (ncCX N)= -ncT N:=by
 calc
  _= -br (ncCX N) (S 0):=by unfold br;abel
  _=_:=by rw [bks_br_center_right];rfl
theorem actual_ncLow_AK(hN:0<N):bksLowRead 0 1 (ncA N*ncK N)=(-6*(N:ℂ))•(ncA N•ncC N)-(4:ℂ)•ncT N:=by
 have T:br ((2:ℂ)•S (N:=N) (0:Fin 2)) ((2:ℂ)•ncCX N)= -((4:ℂ)•ncT N):=by
   rw [nc_br_smulC_left,nc_br_smulC_right,smul_smul,nc_br_X_CX,smul_neg];norm_num
 have H:ncA N•((-6*(N:Poly 2 N))•ncC N)=(-6*(N:ℂ))•(ncA N•ncC N):=by
   apply Matrix.ext;intro i j
   simp [Matrix.smul_apply,smul_eq_mul,MvPolynomial.smul_eq_C_mul,map_natCast,map_neg,map_mul,map_ofNat] <;>ring
 rw [ncLow_AK_prod hN,actual_ncLow_K,ncGrad_AX hN,ncGrad_KY,H,T];abel
lemma nc_gauss_br(u v:Fin N)(A B:Mat N (Poly 2 N)):gaussMat u v (br A B)=br (gaussMat u v A) B+br A (gaussMat u v B):=by unfold br;rw [gaussMat_sub,gaussMat_mul,gaussMat_mul];noncomm_ring
lemma ncK_gauss(u v:Fin N):totalGauss u v (ncK N)=0:=by
 have H:gaussMat u v (ncC N)=br (E (u,v)) (ncC N):=by
   unfold ncC ncX ncY;rw [nc_gauss_br,actual_gaussMat_Z,actual_gaussMat_Z];unfold br;noncomm_ring
 rw [ncK,gauss_trace,gaussMat_mul,H]
 have T:br (E (u,v)) (ncC N)*ncC N+ncC N*br (E (u,v)) (ncC N)=br (E (u,v)) (ncC N*ncC N):=by unfold br;noncomm_ring
 rw [T,trace_br_zero]
lemma ncA_gauss(u v:Fin N):totalGauss u v (ncA N)=0:=invCoord_gauss 0 u v
theorem actual_ncAK_gauss(u v:Fin N):totalGauss u v (ncA N*ncK N)=0:=by rw [totalGauss_product,ncA_gauss,ncK_gauss,zero_mul,mul_zero,add_zero]
#print axioms actual_ncLow_AK
#print axioms actual_ncAK_gauss
end AdS5CFT4.Protected.TwoLoopBPS
