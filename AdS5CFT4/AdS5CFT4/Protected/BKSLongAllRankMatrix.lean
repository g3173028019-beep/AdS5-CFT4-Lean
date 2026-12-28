import AdS5CFT4.Protected.BKSLongSRows
import AdS5CFT4.Protected.BKSLongRankThreeGram
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open scoped Classical BigOperators ComplexConjugate
variable {N:ℕ}
def ncLongBasis(N:ℕ):Fin 3→Poly 2 N:=![ncA N*ncK N,ncR N,ncS4 N]
def ncLongM2(N:ℕ):Mat 3 ℂ:=!![12*(N:ℂ),-20,-4;-8,20*(N:ℂ),4*(N:ℂ);0,-20*(N:ℂ),0]
def ncLongM4(N:ℕ):Mat 3 ℂ:=!![-(48*(N:ℂ)^2+64),200*(N:ℂ),48*(N:ℂ);72*(N:ℂ),-(100*(N:ℂ)^2+40),-(24*(N:ℂ)^2+8);-64*(N:ℂ),160*(N:ℂ)^2,32*(N:ℂ)^2]
lemma ncLongBasis_gauss(i:Fin 3)(u v:Fin N):totalGauss u v (ncLongBasis N i)=0:=by
 fin_cases i
 · exact actual_ncAK_gauss u v
 · exact ncR_gauss u v
 · exact ncS4_gauss u v
theorem actual_ncLongBasis_D2(hN:0<N)(i:Fin 3):D2 0 1 (ncLongBasis N i)=∑j:Fin 3,C (ncLongM2 N j i)*ncLongBasis N j:=by
 fin_cases i
 · change D2 0 1 (ncA N*ncK N)=_;rw [actual_ncD2AK hN]
   norm_num [ncLongBasis,ncLongM2,Fin.sum_univ_three,map_mul,map_natCast,map_neg,map_ofNat] <;>ring
 · change D2 0 1 (ncR N)=_;rw [actual_ncD2R hN]
   norm_num [ncLongBasis,ncLongM2,Fin.sum_univ_three,map_mul,map_natCast,map_neg,map_ofNat] <;>ring
 · change D2 0 1 (ncS4 N)=_;rw [actual_ncD2S hN]
   norm_num [ncLongBasis,ncLongM2,Fin.sum_univ_three,map_mul,map_natCast,map_neg,map_ofNat] <;>ring
theorem actual_ncLongBasis_D4(hN:0<N)(i:Fin 3):D4 (ncLongBasis N i)=∑j:Fin 3,C (ncLongM4 N j i)*ncLongBasis N j:=by
 fin_cases i
 · change D4 (ncA N*ncK N)=_;rw [actual_ncD4AK hN]
   norm_num [ncLongBasis,ncLongM4,Fin.sum_univ_three,map_mul,map_natCast,map_neg,map_add,map_pow,map_ofNat] <;>ring
 · change D4 (ncR N)=_;rw [actual_ncD4R hN]
   norm_num [ncLongBasis,ncLongM4,Fin.sum_univ_three,map_mul,map_natCast,map_neg,map_add,map_pow,map_ofNat] <;>ring
 · change D4 (ncS4 N)=_;rw [actual_ncD4S hN]
   norm_num [ncLongBasis,ncLongM4,Fin.sum_univ_three,map_mul,map_natCast,map_neg,map_add,map_pow,map_ofNat] <;>ring
lemma ncLongM2_real(i j:Fin 3):conj (ncLongM2 N i j)=ncLongM2 N i j:=by
 fin_cases i <;>fin_cases j <;> norm_num [ncLongM2,map_mul,map_neg,map_ofNat]
lemma ncLongM4_real(i j:Fin 3):conj (ncLongM4 N i j)=ncLongM4 N i j:=by
 fin_cases i <;>fin_cases j <;> norm_num [ncLongM4,map_mul,map_neg,map_add,map_pow,map_ofNat]
def ncGramMatrix(N:ℕ):Mat 3 ℂ:=fun i j=>Gaussian.inner (ncLongBasis N i) (ncLongBasis N j)
theorem actual_ncGramM2(hN:0<N):(ncLongM2 N).transpose*ncGramMatrix N=ncGramMatrix N*ncLongM2 N:=by
 apply Matrix.ext;intro i j
 have H:=actual_ncD2_hermitian (ncLongBasis N i) (ncLongBasis N j)
 rw [actual_ncLongBasis_D2 hN i,actual_ncLongBasis_D2 hN j,inner_sum_left,inner_sum_right] at H
 simp only [inner_const_mul_actual_left,inner_const_mul_actual_right,ncLongM2_real] at H
 simp only [Matrix.mul_apply,transpose_apply,ncGramMatrix]
 calc
  _=∑k:Fin 3,ncLongM2 N k i*Gaussian.inner (ncLongBasis N k) (ncLongBasis N j):=rfl
  _=∑k:Fin 3,ncLongM2 N k j*Gaussian.inner (ncLongBasis N i) (ncLongBasis N k):=H
  _=_:=by apply sum_congr rfl;intro k hk;ring
theorem actual_ncGramM4(hN:0<N):(ncLongM4 N).transpose*ncGramMatrix N=ncGramMatrix N*ncLongM4 N:=by
 apply Matrix.ext;intro i j
 have H:=actual_ncD4_hermitian (ncLongBasis N i) (ncLongBasis N j) (ncLongBasis_gauss i) (ncLongBasis_gauss j)
 rw [actual_ncLongBasis_D4 hN i,actual_ncLongBasis_D4 hN j,inner_sum_left,inner_sum_right] at H
 simp only [inner_const_mul_actual_left,inner_const_mul_actual_right,ncLongM4_real] at H
 simp only [Matrix.mul_apply,transpose_apply,ncGramMatrix]
 calc
  _=∑k:Fin 3,ncLongM4 N k i*Gaussian.inner (ncLongBasis N k) (ncLongBasis N j):=rfl
  _=∑k:Fin 3,ncLongM4 N k j*Gaussian.inner (ncLongBasis N i) (ncLongBasis N k):=H
  _=_:=by apply sum_congr rfl;intro k hk;ring
#print axioms actual_ncLongBasis_D2
#print axioms actual_ncLongBasis_D4
#print axioms actual_ncGramM2
#print axioms actual_ncGramM4
end AdS5CFT4.Protected.TwoLoopBPS
