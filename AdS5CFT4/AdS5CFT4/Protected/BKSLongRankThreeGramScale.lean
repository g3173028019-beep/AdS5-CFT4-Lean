import AdS5CFT4.Protected.BKSLongRankThreeGram
import AdS5CFT4.Protected.BKSLongRankThreeSourceMean
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2)
open scoped Classical ComplexConjugate BigOperators
def ncNormF:ℂ:=Gaussian.inner (ncSource 3) (ncSource 3)
def ncSrcU:ℂ:=Gaussian.inner ncLongU (ncSource 3)
def ncSrcR:ℂ:=Gaussian.inner ncLongR (ncSource 3)
lemma ncSrcU_read:ncSrcU= -(3:ℂ)/4*ncNormF:=by
 have H:=actual_ncD2_hermitian (ncSource 3) (ncSource 3)
 rw [actual_ncSource_mean,ncSeed_D23,inner_const_mul_actual_left] at H
 simp only [map_neg,map_ofNat] at H
 have T:(-16:ℂ)*ncSrcU=12*ncNormF:=by simpa only [ncSrcU,ncNormF,ncLongU] using H
 linear_combination (-1/16:ℂ)*T
lemma ncSrc_UEq:36*ncSrcU-8*ncSrcR= -16*ncGram11:=by
 have H:=actual_ncD2_hermitian ncLongU (ncSource 3)
 rw [ncLongU,actual_rank3_long_D2AK,ncSeed_D23] at H
 have T:Gaussian.inner (C (36:ℂ)*ncLongU-C (8:ℂ)*ncLongR) (ncSource 3)=Gaussian.inner ncLongU (C (-16:ℂ)*ncLongU):=by simpa only [ncLongU,ncLongR,map_ofNat,map_neg] using H
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,inner_const_mul_actual_left,inner_const_mul_actual_right] at T
 simpa only [map_ofNat,map_neg,ncSrcU,ncSrcR,ncGram11] using T
lemma ncSrc_REq: -30*ncSrcU+40*ncSrcR=30*ncGram11:=by
 have H:=actual_ncD2_hermitian ncLongR (ncSource 3)
 rw [ncLongR,actual_rank3_long_D2R,ncSeed_D23] at H
 have T:Gaussian.inner (C (-30:ℂ)*ncLongU+C (40:ℂ)*ncLongR) (ncSource 3)=Gaussian.inner ncLongR (C (-16:ℂ)*ncLongU):=by simpa only [ncLongU,ncLongR,map_ofNat,map_neg] using H
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,inner_const_mul_actual_left,inner_const_mul_actual_right] at T
 simp only [map_ofNat,map_neg,ncGram21_eq,actual_ncGram_shape.1] at T
 change (-30:ℂ)*ncSrcU+40*ncSrcR=_ at T
 linear_combination T
theorem actual_ncGram_source_ratios:ncGram11=(9:ℂ)/4*ncNormF ∧ ncGram12= -(135:ℂ)/32*ncNormF ∧ ncGram22=(675:ℂ)/64*ncNormF ∧ ncSrcU= -(3:ℂ)/4*ncNormF ∧ ncSrcR=(9:ℂ)/8*ncNormF:=by
 have G:ncGram11= -3*ncSrcU:=by linear_combination (1/10:ℂ)*ncSrc_UEq+(1/50:ℂ)*ncSrc_REq
 have E:ncGram11=(9:ℂ)/4*ncNormF:=by rw [G,ncSrcU_read];ring
 have R:ncSrcR=(9:ℂ)/8*ncNormF:=by have T:=ncSrc_UEq;rw [ncSrcU_read,E] at T;linear_combination (-1/8:ℂ)*T
 refine ⟨E,?_,?_,ncSrcU_read,R⟩
 · rw [actual_ncGram_shape.1,E];ring
 · rw [actual_ncGram_shape.2,E];ring
#print axioms actual_ncGram_source_ratios
end AdS5CFT4.Protected.TwoLoopBPS
