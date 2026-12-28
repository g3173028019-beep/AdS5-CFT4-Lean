import AdS5CFT4.Protected.BKSLongSLow
import AdS5CFT4.Protected.BKSLongD2Rows
import AdS5CFT4.Protected.BKSLongD4Rows
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open scoped Classical BigOperators
variable {N:ℕ}
lemma ncS4_gauss(u v:Fin N):totalGauss u v (ncS4 N)=0:=by
 have G(a:Fin 2):gaussMat u v (S (N:=N) a)=br (E (u,v)) (S a):=actual_gaussMat_S a u v
 have H:gaussMat u v (ncC N)=br (E (u,v)) (ncC N):=by
   unfold ncC ncX ncY;rw [nc_gauss_br,actual_gaussMat_Z,actual_gaussMat_Z];unfold br;noncomm_ring
 rw [ncS4,gauss_trace,gaussMat_mul,gaussMat_mul,gaussMat_mul,H,G]
 have T:((br (E (u,v)) (ncC N)*S (N:=N) (0:Fin 2)+ncC N*br (E (u,v)) (S 0))*ncC N+ncC N*S 0*br (E (u,v)) (ncC N))*S 0+ncC N*S 0*ncC N*br (E (u,v)) (S 0)=br (E (u,v)) (ncC N*S 0*ncC N*S 0):=by unfold br;noncomm_ring
 rw [T,trace_br_zero]
theorem actual_ncD2S(hN:0<N):D2 0 1 (ncS4 N)=4*(N:Poly 2 N)*ncR N-4*(ncA N*ncK N):=by
 rw [D2,actual_U2_lowRead]
 change -2*trace (invComm N*bksLowRead 0 1 (ncS4 N))=_
 rw [←ncC_center,actual_ncLow_S hN]
 simp only [mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,MvPolynomial.smul_eq_C_mul,smul_eq_mul,ncTrace_C_T,ncK,map_mul,map_neg,map_natCast,map_ofNat]
 ring
theorem actual_ncD4S(hN:0<N):D4 (ncS4 N)=48*(N:Poly 2 N)*(ncA N*ncK N)-(24*(N:Poly 2 N)^2+8)*ncR N+32*(N:Poly 2 N)^2*ncS4 N:=by
 rw [ncD4_vTrace _ ncS4_gauss,actual_ncLow_S hN,map_add,(ncVTrace N).map_smul (2*(N:ℂ)) _,(ncVTrace N).map_smul (2:ℂ) _,ncVTrace_T hN,ncVTrace_AC hN]
 simp only [MvPolynomial.smul_eq_C_mul,map_mul,map_natCast,map_ofNat];ring
#print axioms ncS4_gauss
#print axioms actual_ncD2S
#print axioms actual_ncD4S
end AdS5CFT4.Protected.TwoLoopBPS
