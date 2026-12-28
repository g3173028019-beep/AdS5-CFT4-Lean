import AdS5CFT4.Protected.BKSLongRankThreeTrace
import AdS5CFT4.Protected.BKSCommWitnessPhysical
import AdS5CFT4.Protected.BKSPurePairMeasuredRayleigh
import AdS5CFT4.Protected.L5BKSMeasuredLongOPE
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2)
open scoped Classical ComplexConjugate BigOperators
lemma ncRank3_quartic:(ncA 3)^2=2*pureTrace 3 (0:Fin 2) 4:=by
 have hX:trace (S (N:=3) (0:Fin 2))=0:=S_trace (by decide) 0
 have H:=ncRank3_polarized (S (N:=3) (0:Fin 2)) (S 0) hX hX
 rw [ncA,invCoord,Matrix.cons_val_zero,pureTrace]
 have T:(S (N:=3) (0:Fin 2))^4=S 0*S 0*S 0*S 0:=by simp [pow_succ]
 rw [T]
 apply mul_left_cancel₀ (show (3:Poly 2 3)≠0 by norm_num)
 linear_combination -H
lemma ncSource_purePair:ncSource 3=C (2:ℂ)*purePair 3 0 1 2 0:=by
 have H:=ncRank3_quartic
 rw [ncA,invCoord,Matrix.cons_val_zero,pureTrace] at H
 rw [actual_ncSource_read,purePair,pureTrace,pureTrace]
 change (trace (S (N:=3) (0:Fin 2)*S 0))^2*trace (S (N:=3) (1:Fin 2)*S 1)=C (2:ℂ)*(trace ((S (N:=3) (0:Fin 2))^4)*trace ((S (N:=3) (1:Fin 2))^2))
 rw [H,pow_two (S (N:=3) (1:Fin 2))];simp only [map_ofNat];ring
theorem actual_ncSource_mean:Gaussian.inner (ncSource 3) (D2 0 1 (ncSource 3))=12*Gaussian.inner (ncSource 3) (ncSource 3):=by
 rw [ncSource_purePair,bks_D2_C]
 simp only [inner_const_mul_actual_left,inner_const_mul_actual_right]
 simp only [map_ofNat]
 rw [actual_bks_D2_measured (N:=3) (by decide) 2 0,actual_bks_purePair_norm]
 norm_num [purePairCharge] <;>ring
#print axioms ncRank3_quartic
#print axioms ncSource_purePair
#print axioms actual_ncSource_mean
end AdS5CFT4.Protected.TwoLoopBPS
