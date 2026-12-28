import AdS5CFT4.Protected.BKSLongRankThreeProjectors
import AdS5CFT4.Protected.BKSLongRankThreeSourceNorm
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4 D4_sub)
open scoped Classical ComplexConjugate BigOperators
lemma ncHt_sub(t:ℝ)(F G:Poly 2 3):ncHt t (F-G)=ncHt t F-ncHt t G:=by unfold ncHt;rw [bks_D2_sub,D4_sub];ring
lemma ncHt_scale(t:ℝ)(c:ℂ)(F:Poly 2 3):ncHt t (C c*F)=C c*ncHt t F:=by unfold ncHt;rw [bks_D2_C,bks_D4_C];ring
lemma ncHt_add(t:ℝ)(F G:Poly 2 3):ncHt t (F+G)=ncHt t F+ncHt t G:=by
 have H:F+G=F-C (-1:ℂ)*G:=by simp
 rw [H,ncHt_sub,ncHt_scale];simp
lemma ncHt_protected_zero(t:ℝ):ncHt t ncProtectedProject=0:=by rw [ncHt,actual_ncProtected_D2,actual_ncProtected_D4,mul_zero,zero_add]
lemma actual_ncHt_source_mean(t:ℝ):Gaussian.inner (ncSource 3) (ncHt t (ncSource 3))=(12-180*(t:ℂ))*ncNormF:=by
 rw [ncHt,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_const_mul_actual_right,actual_ncSource_mean,actual_ncSource_D4_mean]
 change 12*ncNormF+(t:ℂ)*(-180*ncNormF)=_;ring
def ncPlusNorm(t:ℝ):ℂ:=Gaussian.inner (ncPlusProject t) (ncPlusProject t)
def ncMinusNorm(t:ℝ):ℂ:=Gaussian.inner (ncMinusProject t) (ncMinusProject t)
lemma ncProject_reverse_orth(t:ℝ):Gaussian.inner (ncMinusProject t) (ncPlusProject t)=0:=by rw [←AdS5CFT4.Perturbative.BargmannTransport.inner_conj,actual_ncProject_orth,map_zero]
theorem actual_ncProject_normsum(t:ℝ):ncPlusNorm t+ncMinusNorm t=(7:ℂ)/25*ncNormF:=by
 have T:=congrArg (fun F:Poly 2 3=>Gaussian.inner F F) (actual_ncProject_sum t)
 simpa only [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,actual_ncProject_orth,ncProject_reverse_orth,zero_add,add_zero,actual_ncLongProject_norm,ncPlusNorm,ncMinusNorm] using T
lemma ncSource_split(t:ℝ):ncSource 3=ncPlusProject t+ncMinusProject t+ncProtectedProject:=by rw [actual_ncProject_sum];unfold ncProtectedProject;abel
lemma ncHt_source_read(t:ℝ):ncHt t (ncSource 3)=C (ncLambdaP t:ℂ)*ncPlusProject t+C (ncLambdaM t:ℂ)*ncMinusProject t:=by
 rw [ncSource_split t,ncHt_add,ncHt_add,ncHt_protected_zero,actual_ncPlus_eig,actual_ncMinus_eig,add_zero]
theorem actual_ncProject_moment(t:ℝ):(ncLambdaP t:ℂ)*ncPlusNorm t+(ncLambdaM t:ℂ)*ncMinusNorm t=(12-180*(t:ℂ))*ncNormF:=by
 have A:Gaussian.inner (ncPlusProject t) ncProtectedProject=0:=ncLongState_protected_orth _ _
 have B:Gaussian.inner (ncMinusProject t) ncProtectedProject=0:=ncLongState_protected_orth _ _
 have A':Gaussian.inner ncProtectedProject (ncPlusProject t)=0:=by rw [←AdS5CFT4.Perturbative.BargmannTransport.inner_conj,A,map_zero]
 have B':Gaussian.inner ncProtectedProject (ncMinusProject t)=0:=by rw [←AdS5CFT4.Perturbative.BargmannTransport.inner_conj,B,map_zero]
 have H:=actual_ncHt_source_mean t
 rw [ncHt_source_read,ncSource_split t] at H
 simpa only [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_const_mul_actual_right,actual_ncProject_orth,ncProject_reverse_orth,A',B',mul_zero,zero_add,add_zero,ncPlusNorm,ncMinusNorm] using H
def ncPlusWeight(t:ℝ):ℂ:=ncPlusNorm t/ncNormF
def ncMinusWeight(t:ℝ):ℂ:=ncMinusNorm t/ncNormF
theorem actual_ncPlusWeight(t:ℝ):ncPlusWeight t=(7:ℂ)/50+(34-1042*(t:ℂ))/(50*(Real.sqrt (ncDisc t):ℂ)):=by
 let s:ℂ:=(Real.sqrt (ncDisc t):ℂ)
 have hs:s≠0:=by change ((Real.sqrt (ncDisc t)):ℂ)≠0;exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (ncDisc_pos t)).ne'
 have G:(ncLambdaP t:ℂ)-(ncLambdaM t:ℂ)=2*s:=by unfold ncLambdaP ncLambdaM s;push_cast;ring
 have E:((ncLambdaP t:ℂ)-(ncLambdaM t:ℂ))*ncPlusNorm t=((12-180*(t:ℂ))-(ncLambdaM t:ℂ)*(7/25:ℂ))*ncNormF:=by linear_combination actual_ncProject_moment t-(ncLambdaM t:ℂ)*actual_ncProject_normsum t
 have T:(12-180*(t:ℂ))-(ncLambdaM t:ℂ)*(7/25:ℂ)=(34-1042*(t:ℂ))/25+(7/25:ℂ)*s:=by unfold ncLambdaM s;push_cast;ring
 rw [G,T] at E
 unfold ncPlusWeight
 apply (div_eq_iff ncNormF_ne_zero).2
 apply mul_left_cancel₀ (mul_ne_zero (by norm_num:(2:ℂ)≠0) hs)
 rw [E]
 change ((34-1042*(t:ℂ))/25+(7/25:ℂ)*s)*ncNormF=2*s*(((7/50:ℂ)+(34-1042*(t:ℂ))/(50*s))*ncNormF)
 field_simp [hs];ring
theorem actual_ncMinusWeight(t:ℝ):ncMinusWeight t=(7:ℂ)/50-(34-1042*(t:ℂ))/(50*(Real.sqrt (ncDisc t):ℂ)):=by
 have S:=congrArg (fun z:ℂ=>z/ncNormF) (actual_ncProject_normsum t)
 simp only [add_div,mul_div_assoc,div_self ncNormF_ne_zero,mul_one] at S
 change ncPlusWeight t+ncMinusWeight t=(7:ℂ)/25 at S
 rw [actual_ncPlusWeight] at S;linear_combination S
lemma ncWeight_balance(t:ℝ):49*ncDisc t-(34-1042*t)^2=10800*(1-22*t)^2:=by unfold ncDisc;ring
theorem actual_ncGram_absolute:ncGram11=23040∧ncGram12= -43200∧ncGram22=108000∧ncSrcU= -7680∧ncSrcR=11520:=by
 have T:=actual_ncGram_source_ratios
 rw [ncNormF,actual_ncSource_norm] at T
 norm_num at T
 exact T
#print axioms actual_ncProject_normsum
#print axioms actual_ncProject_moment
#print axioms actual_ncPlusWeight
#print axioms actual_ncMinusWeight
#print axioms actual_ncGram_absolute
end AdS5CFT4.Protected.TwoLoopBPS
