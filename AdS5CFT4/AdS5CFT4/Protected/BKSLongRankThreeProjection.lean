import AdS5CFT4.Protected.BKSLongRankThreeState
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open scoped Classical ComplexConjugate BigOperators
def ncLongProject:Poly 2 3:=ncLongState (-8/15) (-8/75)
def ncProtectedProject:Poly 2 3:=ncSource 3-ncLongProject
theorem actual_ncLongProject_D2:D2 0 1 ncLongProject=D2 0 1 (ncSource 3):=by
 rw [ncLongProject,actual_ncLongState_D2,ncSeed_D23]
 have A:36*(-8/15:ℂ)-30*(-8/75:ℂ)= -16:=by norm_num
 have B: -8*(-8/15:ℂ)+40*(-8/75:ℂ)=0:=by norm_num
 rw [A,B];simp [ncLongState,ncLongU]
theorem actual_ncProtected_D2:D2 0 1 ncProtectedProject=0:=by rw [ncProtectedProject,bks_D2_sub,actual_ncLongProject_D2,sub_self]
theorem actual_ncProtected_D4:D4 ncProtectedProject=0:=actual_BKS_D2_kernel_D4 _ actual_ncProtected_D2
lemma ncProtected_U_orth:Gaussian.inner ncLongU ncProtectedProject=0:=by
 rw [ncProtectedProject,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,ncLongProject,ncLongState,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,inner_const_mul_actual_right,inner_const_mul_actual_right]
 change ncSrcU-((-8/15:ℂ)*ncGram11-(-(-8/75:ℂ))*ncGram12)=0
 rw [actual_ncGram_source_ratios.2.2.2.1,actual_ncGram_source_ratios.1,actual_ncGram_source_ratios.2.1];ring
lemma ncProtected_R_orth:Gaussian.inner ncLongR ncProtectedProject=0:=by
 rw [ncProtectedProject,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,ncLongProject,ncLongState,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,inner_const_mul_actual_right,inner_const_mul_actual_right,ncGram21_eq]
 change ncSrcR-((-8/15:ℂ)*ncGram12-(-(-8/75:ℂ))*ncGram22)=0
 rw [actual_ncGram_source_ratios.2.2.2.2,actual_ncGram_source_ratios.2.1,actual_ncGram_source_ratios.2.2.1];ring
lemma ncProtected_P_orth:Gaussian.inner ncLongProject ncProtectedProject=0:=by
 rw [ncLongProject,ncLongState,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,inner_const_mul_actual_left,inner_const_mul_actual_left,ncProtected_U_orth,ncProtected_R_orth,mul_zero,mul_zero,sub_self]
lemma ncLongProject_source:Gaussian.inner ncLongProject (ncSource 3)=(7:ℂ)/25*ncNormF:=by
 rw [ncLongProject,ncLongState,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,inner_const_mul_actual_left,inner_const_mul_actual_left]
 change conj (-8/15:ℂ)*ncSrcU-conj (-(-8/75:ℂ))*ncSrcR=_
 rw [actual_ncGram_source_ratios.2.2.2.1,actual_ncGram_source_ratios.2.2.2.2]
 norm_num [map_div₀,map_ofNat] <;>ring
theorem actual_ncLongProject_norm:Gaussian.inner ncLongProject ncLongProject=(7:ℂ)/25*ncNormF:=by
 have H:=ncProtected_P_orth
 rw [ncProtectedProject,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,ncLongProject_source] at H
 linear_combination -H
theorem actual_ncProtectedProject_norm:Gaussian.inner ncProtectedProject ncProtectedProject=(18:ℂ)/25*ncNormF:=by
 have H:Gaussian.inner ncProtectedProject ncLongProject=0:=by rw [←AdS5CFT4.Perturbative.BargmannTransport.inner_conj,ncProtected_P_orth,map_zero]
 have E:ncLongProject+ncProtectedProject=ncSource 3:=by unfold ncProtectedProject;abel
 have T:=congrArg (fun p:Poly 2 3=>Gaussian.inner p p) E
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,H,ncProtected_P_orth,zero_add,add_zero,actual_ncLongProject_norm] at T
 change (7:ℂ)/25*ncNormF+Gaussian.inner ncProtectedProject ncProtectedProject=ncNormF at T
 linear_combination T
theorem actual_ncSource_D4_mean:Gaussian.inner (ncSource 3) (D4 (ncSource 3))= -180*ncNormF:=by
 rw [←actual_ncD4_hermitian (ncSource 3) (ncSource 3) (actual_ncSource_gauss 3) (actual_ncSource_gauss 3),ncSeed_D43,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,inner_const_mul_actual_left,inner_const_mul_actual_left]
 simp only [map_ofNat]
 change 192*ncSrcU-32*ncSrcR=_
 rw [actual_ncGram_source_ratios.2.2.2.1,actual_ncGram_source_ratios.2.2.2.2];ring
#print axioms actual_ncProtected_D2
#print axioms actual_ncProtected_D4
#print axioms actual_ncLongProject_norm
#print axioms actual_ncProtectedProject_norm
#print axioms actual_ncSource_D4_mean
end AdS5CFT4.Protected.TwoLoopBPS
