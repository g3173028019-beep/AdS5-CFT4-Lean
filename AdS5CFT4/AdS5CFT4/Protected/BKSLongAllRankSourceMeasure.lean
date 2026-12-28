import AdS5CFT4.Protected.BKSLongAllRankYLap
import AdS5CFT4.Protected.BKSLongRankThreeSourceNorm
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.HoloTrace (center obs actual_center_left)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate BigOperators
variable {N:ℕ}
lemma ncA_center: center N (obs [0,0]:Poly 2 N)=ncA N:=by
 rw [center_obs_to_S];simp only [ncA,invCoord,Matrix.cons_val_zero,l5CenteredWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Matrix.mul_one]
lemma ncK_center:center N (ncK N)=ncK N:=by
 have T(a:Fin 2):((center (F:=Fin 2) N).toRingHom.mapMatrix (Z (N:=N) a))=S a:=center_letter_to_S a
 have S0:((center (F:=Fin 2) N).toRingHom.mapMatrix (ncC N))=ncC N:=by
   calc _=br (S (N:=N) (0:Fin 2)) (S 1):=by simp only [ncC,ncX,ncY,br,map_sub,map_mul,T]
        _=_:=ncC_center.symm
 unfold ncK
 change (center (F:=Fin 2) N).toRingHom (trace (ncC N*ncC N))=_
 rw [map_trace_ring,map_mul,S0]
lemma ncAllU_center:center N ((obs [0,0]:Poly 2 N)*ncK N)=ncA N*ncK N:=by rw [map_mul,ncA_center,ncK_center]
lemma ncAllF_center:center N ((obs [1,1]:Poly 2 N)*(obs [0,0])^2)=ncSource N:=by rw [map_mul,map_pow,ncA_center,l5_light_center,ncSource_factor];ring
lemma ncA_pow_center:center N ((obs [0,0]:Poly 2 N)^2)=(ncA N)^2:=by rw [map_pow,ncA_center]
lemma ncA_quadNorm(hN:0<N):Gaussian.inner ((ncA N)^2) ((ncA N)^2)=8*((N:ℂ)^2-1)*((N:ℂ)^2+1):=by
 have A:ncA N=bksTag 0 (bksOneTrace N 2):=by rw [bksTag_oneTrace,ncA,invCoord,Matrix.cons_val_zero,pureTrace,pow_two]
 have Y:l5Light N=bksTag 1 (bksOneTrace N 2):=(bksTag_oneTrace 1 2).symm
 calc
  _=Gaussian.inner ((l5Light N)^2) ((l5Light N)^2):=by simp only [A,Y,←map_pow,actual_bksTag_inner]
  _=_:=by rw [pow_two,nc_light_square_norm hN]
theorem actual_ncAllSourcePair(hN:0<N):Gaussian.inner (ncA N*ncK N) (ncSource N)= -32*(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2+1):=by
 have H:Gaussian.inner (ncSource N) (ncA N*ncK N)= -32*(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2+1):=by
   rw [←ncAllF_center,←ncAllU_center,←actual_center_left hN.ne',ncAllU_center,actual_l5_Ylap_adjoint,actual_ncU_Ylap hN]
   rw [show (-4*(N:Poly 2 N))=C (-4*(N:ℂ)) by simp only [map_mul,map_neg,map_ofNat,map_natCast],inner_const_mul_actual_right,←ncA_pow_center,actual_center_left hN.ne',ncA_pow_center,ncA_quadNorm hN];ring
 rw [←inner_conj,H];simp only [map_mul,map_pow,map_neg,map_add,map_sub,map_natCast,map_ofNat,map_one]
theorem actual_ncAllSourceNorm(hN:0<N):Gaussian.inner (ncSource N) (ncSource N)=16*((N:ℂ)^2-1)^2*((N:ℂ)^2+1):=by
 rw [←ncAllF_center,←actual_center_left hN.ne',ncAllF_center,actual_l5_Ylap_adjoint,actual_ncSource_Ylap hN]
 rw [show (2*((N:Poly 2 N)^2-1))=C (2*((N:ℂ)^2-1)) by simp only [map_mul,map_sub,map_pow,map_natCast,map_one,map_ofNat],inner_const_mul_actual_right,←ncA_pow_center,actual_center_left hN.ne',ncA_pow_center,ncA_quadNorm hN];ring
#print axioms actual_ncAllSourcePair
#print axioms actual_ncAllSourceNorm
end AdS5CFT4.Protected.TwoLoopBPS
