import AdS5CFT4.Protected.BKSLongD4Rows
import AdS5CFT4.Protected.BKSLongD2Rows
import AdS5CFT4.Protected.L5BKSMeasuredLongOPE
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open AdS5CFT4.Perturbative.BargmannTransport (inner_add_left inner_add_right inner_sub_left inner_sub_right inner_conj)
open scoped Classical ComplexConjugate BigOperators
variable {N:ℕ}
lemma actual_ncD2_hermitian(F G:Poly 2 N):Gaussian.inner (D2 0 1 F) G=Gaussian.inner F (D2 0 1 G):=by
 rw [actual_BKS_D2_H,actual_BKS_D2_H]
 have T(P:Poly 2 N):2*AdS5CFT4.Perturbative.HolomorphicFterm.H P=2•AdS5CFT4.Perturbative.HolomorphicFterm.H P:=by simp [nsmul_eq_mul]
 rw [T,T,inner_nsmul_actual,inner_nsmul_actual_right,AdS5CFT4.Perturbative.HolomorphicFterm.actual_hermitian]
lemma actual_ncD4_cross(F G:Poly 2 N)(h:∀u v:Fin N,totalGauss u v F=0):Gaussian.inner (D4 F) G= -2*((∑i:Fin N,∑j:Fin N,Gaussian.inner (cubicLowRead 0 i j F) (cubicLowRead 0 i j G))+(∑i:Fin N,∑j:Fin N,Gaussian.inner (cubicLowRead 1 i j F) (cubicLowRead 1 i j G))):=by
 rw [actual_BKS_D4_gauss_direct F h,actual_bksDirect_cubicAdjacency,actual_bksDirect_cubicAdjacency]
 have T: -2*(cubicAdjacency 0 F+cubicAdjacency 1 F)= -(2•(cubicAdjacency 0 F+cubicAdjacency 1 F)):=by simp only [nsmul_eq_mul];ring
 rw [T,dirichlet_inner_neg,inner_nsmul_actual,AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,actual_cubic_Gram,actual_cubic_Gram];norm_num <;>ring
lemma actual_ncD4_hermitian(F G:Poly 2 N)(hF:∀u v:Fin N,totalGauss u v F=0)(hG:∀u v:Fin N,totalGauss u v G=0):Gaussian.inner (D4 F) G=Gaussian.inner F (D4 G):=by
 rw [actual_ncD4_cross F G hF,←inner_conj (D4 G) F,actual_ncD4_cross G F hG]
 simp only [map_mul,map_neg,map_ofNat,map_add,map_sum,inner_conj]
def ncLongU:Poly 2 3:=ncA 3*ncK 3
def ncLongR:Poly 2 3:=ncR 3
def ncGram11:ℂ:=Gaussian.inner ncLongU ncLongU
def ncGram12:ℂ:=Gaussian.inner ncLongU ncLongR
def ncGram22:ℂ:=Gaussian.inner ncLongR ncLongR
lemma ncLongU_gauss(u v:Fin 3):totalGauss u v ncLongU=0:=actual_ncAK_gauss u v
lemma ncLongR_gauss(u v:Fin 3):totalGauss u v ncLongR=0:=ncR_gauss u v
lemma ncGram_D2_eq:36*ncGram12-8*ncGram22= -30*ncGram11+40*ncGram12:=by
 have H:=actual_ncD2_hermitian ncLongU ncLongR
 rw [ncLongU,ncLongR,actual_rank3_long_D2AK,actual_rank3_long_D2R] at H
 have T:Gaussian.inner (C (36:ℂ)*ncLongU-C (8:ℂ)*ncLongR) ncLongR=Gaussian.inner ncLongU (C (-30:ℂ)*ncLongU+C (40:ℂ)*ncLongR):=by simpa only [ncLongU,ncLongR,map_ofNat,map_neg] using H
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_const_mul_actual_left,inner_const_mul_actual_right] at T
 simpa only [map_ofNat,map_neg,ncGram11,ncGram12,ncGram22] using T
lemma ncGram_D4_eq: -528*ncGram12+152*ncGram22=840*ncGram11-460*ncGram12:=by
 have H:=actual_ncD4_hermitian ncLongU ncLongR ncLongU_gauss ncLongR_gauss
 rw [ncLongU,ncLongR,actual_rank3_long_D4AK,actual_rank3_long_D4R] at H
 have T:Gaussian.inner (C (-528:ℂ)*ncLongU+C (152:ℂ)*ncLongR) ncLongR=Gaussian.inner ncLongU (C (840:ℂ)*ncLongU-C (460:ℂ)*ncLongR):=by simpa only [ncLongU,ncLongR,map_ofNat,map_neg] using H
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,inner_const_mul_actual_left,inner_const_mul_actual_right] at T
 simpa only [map_ofNat,map_neg,ncGram11,ncGram12,ncGram22] using T
theorem actual_ncGram_shape:ncGram12= -(15:ℂ)/8*ncGram11 ∧ ncGram22=(75:ℂ)/16*ncGram11:=by
 constructor
 · linear_combination (-19/144:ℂ)*ncGram_D2_eq+(-1/144:ℂ)*ncGram_D4_eq
 · linear_combination (-17/288:ℂ)*ncGram_D2_eq+(1/288:ℂ)*ncGram_D4_eq
lemma ncGram21_eq:Gaussian.inner ncLongR ncLongU=ncGram12:=by
 calc
  _ = conj ncGram12 := (inner_conj ncLongU ncLongR).symm
  _ = -(15:ℂ)/8*ncGram11 := by
    rw [actual_ncGram_shape.1,map_mul,show conj ((-(15:ℂ))/8)= -(15:ℂ)/8 by norm_num [map_div₀,map_ofNat],show conj ncGram11=ncGram11 by unfold ncGram11;exact inner_conj _ _]
  _ = _ := actual_ncGram_shape.1.symm
#print axioms actual_ncD4_hermitian
#print axioms actual_ncGram_shape
#print axioms ncGram21_eq
end AdS5CFT4.Protected.TwoLoopBPS
