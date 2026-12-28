import AdS5CFT4.Protected.BKSLongAllRankMatrix
import AdS5CFT4.Protected.BKSCommWitnessPhysical
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open AdS5CFT4.Perturbative.BargmannTransport (inner_add_left inner_sub_left inner_sub_right)
open scoped Classical ComplexConjugate BigOperators
variable {N:ℕ}
def ncAllPcoef(N:ℕ):ℂ:= -4*(N:ℂ)/(3*(N:ℂ)^2-2)
def ncAllScoef(N:ℕ):ℂ:= -8/(3*(N:ℂ)^2-2)
def ncAllProject(N:ℕ):Poly 2 N:=C (ncAllPcoef N)*(ncA N*ncK N)+C (ncAllScoef N)*ncS4 N
def ncAllProtected(N:ℕ):Poly 2 N:=ncSource N-ncAllProject N
lemma ncDen_nonzero(hN:2≤N):3*(N:ℂ)^2-2≠0:=by
 have T:(2:ℝ)≤N:=by exact_mod_cast hN
 exact_mod_cast (show 3*(N:ℝ)^2-2≠0 by nlinarith)
lemma ncAllPcoef_real(N:ℕ):conj (ncAllPcoef N)=ncAllPcoef N:=by simp [ncAllPcoef,map_div₀,map_mul,map_sub,map_pow,map_neg,map_ofNat]
lemma ncAllScoef_real(N:ℕ):conj (ncAllScoef N)=ncAllScoef N:=by simp [ncAllScoef,map_div₀,map_mul,map_sub,map_pow,map_neg,map_ofNat]
lemma ncD2_add(F G:Poly 2 N):D2 0 1 (F+G)=D2 0 1 F+D2 0 1 G:=by simp only [actual_BKS_D2_H,AdS5CFT4.Perturbative.HolomorphicFterm.H,AdS5CFT4.Perturbative.HolomorphicFterm.low_add,mul_add,Finset.sum_add_distrib]
theorem actual_ncAllProj_D2(hN:2≤N):D2 0 1 (ncAllProject N)=D2 0 1 (ncSource N):=by
 rw [ncAllProject,ncD2_add,bks_D2_C,bks_D2_C,actual_ncD2AK (by omega),actual_ncD2S (by omega),actual_ncSeed_D2 (by omega),←ncK_seed]
 have P:12*(N:ℂ)*ncAllPcoef N-4*ncAllScoef N= -16:=by
   unfold ncAllPcoef ncAllScoef
   rw [←mul_div_assoc,←mul_div_assoc,←sub_div]
   apply (div_eq_iff (ncDen_nonzero hN)).2
   ring
 have R: -8*ncAllPcoef N+4*(N:ℂ)*ncAllScoef N=0:=by
   unfold ncAllPcoef ncAllScoef
   ring
 have P' := congrArg (C:ℂ→+*Poly 2 N) P
 have R' := congrArg (C:ℂ→+*Poly 2 N) R
 simp only [map_mul,map_add,map_sub,map_neg,map_natCast,map_ofNat,map_zero] at P' R'
 linear_combination (ncA N*ncK N)*P'+ncR N*R'
theorem actual_ncAllProtected_D2(hN:2≤N):D2 0 1 (ncAllProtected N)=0:=by rw [ncAllProtected,bks_D2_sub,actual_ncAllProj_D2 hN,sub_self]
theorem actual_ncAllProtected_D4(hN:2≤N):D4 (ncAllProtected N)=0:=actual_BKS_D2_kernel_D4 _ (actual_ncAllProtected_D2 hN)
lemma ncAll_zero_right(F:Poly 2 N):Gaussian.inner F (0:Poly 2 N)=0:=by unfold Gaussian.inner;simp only [map_zero,mul_zero,MeasureTheory.integral_zero]
theorem actual_ncAllProtected_orth(hN:2≤N)(i:Fin 3):Gaussian.inner (ncLongBasis N i) (ncAllProtected N)=0:=by
 let u:=Gaussian.inner (ncLongBasis N 0) (ncAllProtected N)
 let r:=Gaussian.inner (ncLongBasis N 1) (ncAllProtected N)
 let s:=Gaussian.inner (ncLongBasis N 2) (ncAllProtected N)
 have H(j:Fin 3): (∑k:Fin 3,ncLongM2 N k j*Gaussian.inner (ncLongBasis N k) (ncAllProtected N))=0:=by
   have T:=actual_ncD2_hermitian (ncLongBasis N j) (ncAllProtected N)
   rw [actual_ncLongBasis_D2 (by omega) j,actual_ncAllProtected_D2 hN,ncAll_zero_right,AdS5CFT4.Perturbative.BargmannTransport.inner_sum_left] at T
   simpa only [inner_const_mul_actual_left,ncLongM2_real] using T
 have A:12*(N:ℂ)*u-8*r=0:=by simpa [ncLongM2,Fin.sum_univ_three,u,r,sub_eq_add_neg] using H 0
 have B: -20*u+20*(N:ℂ)*r-20*(N:ℂ)*s=0:=by simpa [ncLongM2,Fin.sum_univ_three,u,r,s,sub_eq_add_neg] using H 1
 have C0: -4*u+4*(N:ℂ)*r=0:=by simpa [ncLongM2,Fin.sum_univ_three,u,r,sub_eq_add_neg] using H 2
 have U:(3*(N:ℂ)^2-2)*u=0:=by linear_combination (N:ℂ)/4*A+C0/2
 have U0:= (mul_eq_zero.mp U).resolve_left (ncDen_nonzero hN)
 have R0:r=0:=by rw [U0] at A;linear_combination (-1/8:ℂ)*A
 have S0:(N:ℂ)*s=0:=by rw [U0,R0] at B;linear_combination (-1/20:ℂ)*B
 have S1:= (mul_eq_zero.mp S0).resolve_left (show (N:ℂ)≠0 by exact_mod_cast (show N≠0 by omega))
 fin_cases i
 · exact U0
 · exact R0
 · exact S1
#print axioms actual_ncAllProj_D2
#print axioms actual_ncAllProtected_D4
#print axioms actual_ncAllProtected_orth
end AdS5CFT4.Protected.TwoLoopBPS
