import AdS5CFT4.Protected.SO6RankTwoRadialTower
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Finset MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Perturbative.QuarticAdjoint (TraceBasis)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate BigOperators
def radVec(m:ℕ):R3:=rtower (m+2) 1
def radH(B:TraceBasis 2 (Fin 3))(m:ℕ):R3:=polynomialFrame B (SixSinglet.fullVertex (SixSinglet.K^(m+2)))
def radMean(m:ℕ):ℂ:=6*((m+2:ℕ):ℂ)*((m+5:ℕ):ℂ)
def radAmp(m:ℕ):ℂ:=6*((m+2:ℕ):ℂ)*((m+1:ℕ):ℂ)
theorem actual_vec_norm(m:ℕ):Gaussian.inner (radVec m) (radVec m)=radialWeight 0 (m+2):=by
 have H:(1:R3).IsHomogeneous 0:=by simpa using (isHomogeneous_C (σ:=Fin 6×Fin 3) (1:ℂ))
 have L:radialLap (1:R3)=0:=by simp [radialLap]
 rw [radVec,actual_rtower_norm _ H L,one_one,mul_one]
theorem actual_radial_row(B:TraceBasis 2 (Fin 3))(m:ℕ):radH B m=C (radMean m)*radVec m-C (radAmp m)*rtower m harm4:=by
 unfold radH radMean radAmp radVec rtower
 rw [actual_rank2_radial_decomp,mul_one];ring
theorem actual_radial_mean(B:TraceBasis 2 (Fin 3))(m:ℕ):Gaussian.inner (radVec m) (radH B m)=radMean m*Gaussian.inner (radVec m) (radVec m):=by
 rw [actual_radial_row,Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,inner_scalarR]
 change radMean m*Gaussian.inner (radVec m) (radVec m)-radAmp m*Gaussian.inner (rtower (m+2) (1:R3)) (rtower m harm4)=_
 rw [actual_radial_harm_orth,mul_zero,sub_zero]
def radResidual(B:TraceBasis 2 (Fin 3))(m:ℕ):R3:=radH B m-C (radMean m)*radVec m
lemma residual_read(B:TraceBasis 2 (Fin 3))(m:ℕ):radResidual B m=C (-radAmp m)*rtower m harm4:=by
 rw [radResidual,actual_radial_row,map_neg];ring
theorem actual_residual_norm(B:TraceBasis 2 (Fin 3))(m:ℕ):Gaussian.inner (radResidual B m) (radResidual B m)=radAmp m^2*radialWeight 4 m*5760:=by
 rw [residual_read,inner_scalarL,inner_scalarR,actual_rtower_norm _ harm_degree4 actual_harm_lap,actual_harm_norm]
 simp only [radAmp,map_neg,map_mul,map_ofNat,map_natCast];ring
lemma radWeight_step(t k:ℕ):radialWeight t (k+1)=radialWeight t k*radialCoeff t k:=by simp only [radialWeight,prod_range_succ]
lemma weight_ne(t k:ℕ):radialWeight t k≠0:=by
 unfold radialWeight
 apply prod_ne_zero_iff.mpr;intro i _
 unfold radialCoeff
 exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast (show i+1≠0 by omega))) (by exact_mod_cast (show 9+t+i≠0 by omega))
lemma actual_weight_ratio(m:ℕ):radialWeight 0 (m+2)*((m+11:ℕ):ℂ)*((m+12:ℕ):ℂ)=190080*((m+2:ℕ):ℂ)*((m+1:ℕ):ℂ)*radialWeight 4 m:=by
 induction m with
 |zero=>norm_num [radialWeight,radialCoeff,prod_range_succ,prod_range_zero]
 |succ m ih=>
   rw [show m+1+2=m+2+1 by omega,radWeight_step 0 (m+2),radWeight_step 4 m]
   simp only [radialCoeff,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at ih ⊢
   linear_combination (4*((m:ℂ)+3)*((m:ℂ)+13))*ih
theorem actual_radial_variance(B:TraceBasis 2 (Fin 3))(m:ℕ):Gaussian.inner (radResidual B m) (radResidual B m)/Gaussian.inner (radVec m) (radVec m)=(12/11:ℂ)*((m+2:ℕ):ℂ)*((m+1:ℕ):ℂ)*((m+11:ℕ):ℂ)*((m+12:ℕ):ℂ):=by
 rw [actual_vec_norm,actual_residual_norm]
 apply (div_eq_iff (weight_ne 0 (m+2))).mpr
 have H:=actual_weight_ratio m
 unfold radAmp
 linear_combination -((12/11:ℂ)*((m+2:ℕ):ℂ)*((m+1:ℕ):ℂ))*H
#print axioms actual_vec_norm
#print axioms actual_radial_mean
#print axioms actual_residual_norm
#print axioms actual_radial_variance
end AdS5CFT4.Protected.RectangularGram
