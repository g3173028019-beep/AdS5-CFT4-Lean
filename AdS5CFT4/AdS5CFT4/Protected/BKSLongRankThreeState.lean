import AdS5CFT4.Protected.BKSLongRankThreeGramScale
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4 D4_sub)
open scoped Classical BigOperators
def ncLongState(a b:ℂ):Poly 2 3:=C a*ncLongU-C (-b)*ncLongR
lemma ncLongState_add(a b c d:ℂ):ncLongState a b+ncLongState c d=ncLongState (a+c) (b+d):=by unfold ncLongState;simp only [map_add,map_neg];ring
lemma ncLongState_scale(c a b:ℂ):C c*ncLongState a b=ncLongState (c*a) (c*b):=by unfold ncLongState;simp only [map_mul,map_neg];ring
lemma ncLongState_zero:ncLongState 0 0=0:=by simp [ncLongState]
theorem actual_ncLongState_D2(a b:ℂ):D2 0 1 (ncLongState a b)=ncLongState (36*a-30*b) (-8*a+40*b):=by
 unfold ncLongState
 rw [bks_D2_sub,bks_D2_C,bks_D2_C,ncLongU,ncLongR,actual_rank3_long_D2AK,actual_rank3_long_D2R]
 simp only [map_mul,map_add,map_sub,map_neg,map_ofNat];ring
theorem actual_ncLongState_D4(a b:ℂ):D4 (ncLongState a b)=ncLongState (-528*a+840*b) (152*a-460*b):=by
 unfold ncLongState
 rw [D4_sub,bks_D4_C,bks_D4_C,ncLongU,ncLongR,actual_rank3_long_D4AK,actual_rank3_long_D4R]
 simp only [map_mul,map_add,map_sub,map_neg,map_ofNat];ring
lemma ncSource_eval:ncEvalHom (ncSource 3)=8:=by
 have T:ncEvalHom (invCoord 3 2)=2:=by
   simp only [invCoord,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
   rw [ncMat_trace,map_mul,ncMat_centerY,←map_mul,←ncInt_trace]
   norm_num [show trace (ncIntY*ncIntY)=2 by decide]
 rw [ncSource,ncSeed,map_mul,map_pow,invPull_X,invPull_X]
 change ncEvalHom ((ncA 3)^2*invCoord 3 2)=8
 rw [map_mul,map_pow,ncEval_A,T];norm_num
lemma ncSource_nonzero:ncSource 3≠0:=by intro H;have T:=ncSource_eval;rw [H,map_zero] at T;norm_num at T
lemma ncNormF_ne_zero:ncNormF≠0:=fun H=>ncSource_nonzero ((Gaussian.inner_self_zero_iff _).mp H)
lemma ncLongState_zero_coeff(a b:ℂ)(H:ncLongState a b=0):a=0 ∧ b=0:=by
 have Z(F:Poly 2 3):Gaussian.inner F (0:Poly 2 3)=0:=by unfold Gaussian.inner; simp only [map_zero,mul_zero,MeasureTheory.integral_zero]
 have E:=congrArg (Gaussian.inner ncLongU) H
 rw [ncLongState,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,inner_const_mul_actual_right,inner_const_mul_actual_right,Z] at E
 change a*ncGram11-(-b)*ncGram12=0 at E
 rw [actual_ncGram_source_ratios.1,actual_ncGram_source_ratios.2.1] at E
 have J:(a*(9:ℂ)/4-b*(135:ℂ)/32)*ncNormF=0:=by linear_combination E
 have E1: a*(9:ℂ)/4-b*(135:ℂ)/32=0:=(mul_eq_zero.mp J).resolve_right ncNormF_ne_zero
 have F:=congrArg (Gaussian.inner ncLongR) H
 rw [ncLongState,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,inner_const_mul_actual_right,inner_const_mul_actual_right,Z,ncGram21_eq,show Gaussian.inner ncLongR ncLongR=ncGram22 by rfl,actual_ncGram_source_ratios.2.1,actual_ncGram_source_ratios.2.2.1] at F
 have J2:(-a*(135:ℂ)/32+b*(675:ℂ)/64)*ncNormF=0:=by linear_combination F
 have E2:-a*(135:ℂ)/32+b*(675:ℂ)/64=0:=(mul_eq_zero.mp J2).resolve_right ncNormF_ne_zero
 constructor
 · linear_combination (16/9:ℂ)*E1+(32/45:ℂ)*E2
 · linear_combination (32/45:ℂ)*E1+(256/675:ℂ)*E2
theorem actual_ncLongState_nonzero(a b:ℂ)(H:a≠0∨b≠0):ncLongState a b≠0:=by intro Z;rcases H with h|h;exact h (ncLongState_zero_coeff a b Z).1;exact h (ncLongState_zero_coeff a b Z).2
#print axioms actual_ncLongState_D2
#print axioms actual_ncLongState_D4
#print axioms actual_ncLongState_nonzero
end AdS5CFT4.Protected.TwoLoopBPS
