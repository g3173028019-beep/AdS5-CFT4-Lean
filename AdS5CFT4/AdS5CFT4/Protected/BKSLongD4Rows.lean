import AdS5CFT4.Protected.BKSLongCubicTraceRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D4)
open scoped Classical BigOperators
variable {N:ℕ}
lemma ncR_gauss(u v:Fin N):totalGauss u v (ncR N)=0:=by
 have H:gaussMat u v (ncCX N)=br (E (u,v)) (ncCX N):=by
   unfold ncCX ncC ncX ncY;simp only [nc_gauss_br,actual_gaussMat_Z];unfold br;noncomm_ring
 rw [ncR,gauss_trace,gaussMat_mul,H]
 have T:br (E (u,v)) (ncCX N)*ncCX N+ncCX N*br (E (u,v)) (ncCX N)=br (E (u,v)) (ncCX N*ncCX N):=by unfold br;noncomm_ring
 rw [T,trace_br_zero]
lemma ncD4_vTrace(F:Poly 2 N)(G:∀u v:Fin N,totalGauss u v F=0):D4 F= -2*ncVTrace N (bksLowRead 0 1 F):=by
 rw [actual_BKS_D4_gauss_direct F G,actual_directMatrix_read,actual_directMatrix_read]
 change -2*(trace (invCubic N 0*directMatrix 0 1 0 F)+trace (invCubic N 1*directMatrix 0 1 1 F))=_
 rw [←ncCX_center,←ncCY_center,actual_nc_direct,actual_nc_direct];rfl
theorem actual_ncD4AK(hN:0<N):D4 (ncA N*ncK N)= -(48*(N:Poly 2 N)^2+64)*(ncA N*ncK N)+72*(N:Poly 2 N)*ncR N-64*(N:Poly 2 N)*ncS4 N:=by
 rw [ncD4_vTrace _ actual_ncAK_gauss,actual_ncLow_AK hN,map_sub,(ncVTrace N).map_smul (-6*(N:ℂ)) (ncA N•ncC N),(ncVTrace N).map_smul (4:ℂ) (ncT N),ncVTrace_AC hN,ncVTrace_T hN]
 simp only [MvPolynomial.smul_eq_C_mul,map_mul,map_neg,map_natCast,map_ofNat];ring
theorem actual_ncD4R(hN:0<N):D4 (ncR N)=200*(N:Poly 2 N)*(ncA N*ncK N)-(100*(N:Poly 2 N)^2+40)*ncR N+160*(N:Poly 2 N)^2*ncS4 N:=by
 have T:(10*(N:Poly 2 N))•ncQmat (S (N:=N) (0:Fin 2)) (ncC N)+(10*ncA N)•ncC N=(10*(N:ℂ))•ncQmat (S 0) (ncC N)+(10:ℂ)•(ncA N•ncC N):=by
   apply Matrix.ext;intro i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,MvPolynomial.smul_eq_C_mul,map_mul,map_natCast,map_ofNat];ring
 rw [ncD4_vTrace _ ncR_gauss,actual_ncR_low_centered hN,T,map_add,(ncVTrace N).map_smul (10*(N:ℂ)) _,(ncVTrace N).map_smul (10:ℂ) _,ncVTrace_Q hN,ncVTrace_AC hN]
 simp only [MvPolynomial.smul_eq_C_mul,map_mul,map_natCast,map_ofNat];ring
theorem actual_rank3_long_D4AK:D4 (ncA 3*ncK 3)= -528*(ncA 3*ncK 3)+152*ncR 3:=by rw [actual_ncD4AK (by decide)];linear_combination 32*actual_ncRank3_relation
theorem actual_rank3_long_D4R:D4 (ncR 3)=840*(ncA 3*ncK 3)-460*ncR 3:=by rw [actual_ncD4R (by decide)];linear_combination -240*actual_ncRank3_relation
#print axioms actual_ncD4AK
#print axioms actual_ncD4R
#print axioms actual_rank3_long_D4AK
#print axioms actual_rank3_long_D4R
end AdS5CFT4.Protected.TwoLoopBPS
