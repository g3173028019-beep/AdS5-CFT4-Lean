import AdS5CFT4.Protected.BKSLongRankThreeProjection
import AdS5CFT4.Protected.BKSLongRankThreeEigen
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open scoped Classical ComplexConjugate BigOperators
def ncX0:ℝ:= -8/15
def ncY0:ℝ:= -8/75
def ncKV1(t:ℝ):ℝ:=ncHa t*ncX0+ncHb t*ncY0
def ncKV2(t:ℝ):ℝ:=ncHc t*ncX0+ncHd t*ncY0
def ncProjectAt(t lam mu:ℝ):Poly 2 3:=ncLongState (((ncKV1 t-mu*ncX0)/(lam-mu):ℝ):ℂ) (((ncKV2 t-mu*ncY0)/(lam-mu):ℝ):ℂ)
lemma ncProject_num(t lam mu:ℝ)(hs:lam+mu=ncHa t+ncHd t)(hc:(ncHa t-mu)*(ncHd t-mu)-ncHb t*ncHc t=0):
 ncHa t*(ncKV1 t-mu*ncX0)+ncHb t*(ncKV2 t-mu*ncY0)=lam*(ncKV1 t-mu*ncX0) ∧ ncHc t*(ncKV1 t-mu*ncX0)+ncHd t*(ncKV2 t-mu*ncY0)=lam*(ncKV2 t-mu*ncY0):=by
 unfold ncKV1 ncKV2
 constructor
 · linear_combination -ncX0*hc-((ncHa t-mu)*ncX0+ncHb t*ncY0)*hs
 · linear_combination -ncY0*hc-(ncHc t*ncX0+(ncHd t-mu)*ncY0)*hs
lemma ncProject_eigen(t lam mu:ℝ)(hs:lam+mu=ncHa t+ncHd t)(hc:(ncHa t-mu)*(ncHd t-mu)-ncHb t*ncHc t=0):ncHt t (ncProjectAt t lam mu)=C (lam:ℂ)*ncProjectAt t lam mu:=by
 have PN:=ncProject_num t lam mu hs hc
 let x:ℝ:=(ncKV1 t-mu*ncX0)/(lam-mu)
 let y:ℝ:=(ncKV2 t-mu*ncY0)/(lam-mu)
 have A:ncHa t*x+ncHb t*y=lam*x:=by dsimp [x,y];simp only [←mul_div_assoc,←add_div];rw [PN.1]
 have B:ncHc t*x+ncHd t*y=lam*y:=by dsimp [x,y];simp only [←mul_div_assoc,←add_div];rw [PN.2]
 change ncHt t (ncLongState (x:ℂ) (y:ℂ))=C (lam:ℂ)*ncLongState (x:ℂ) (y:ℂ)
 rw [actual_ncHt_state,ncLongState_scale]
 have E1:(ncHa t:ℂ)*(x:ℂ)+(ncHb t:ℂ)*(y:ℂ)=(lam:ℂ)*(x:ℂ):=by exact_mod_cast A
 have E2:(ncHc t:ℂ)*(x:ℂ)+(ncHd t:ℂ)*(y:ℂ)=(lam:ℂ)*(y:ℂ):=by exact_mod_cast B
 rw [E1,E2]
def ncPlusProject(t:ℝ):Poly 2 3:=ncProjectAt t (ncLambdaP t) (ncLambdaM t)
def ncMinusProject(t:ℝ):Poly 2 3:=ncProjectAt t (ncLambdaM t) (ncLambdaP t)
theorem actual_ncPlus_eig(t:ℝ):ncHt t (ncPlusProject t)=C (ncLambdaP t:ℂ)*ncPlusProject t:=ncProject_eigen t _ _ (ncLambda_sum t) (ncLambda_charM t)
theorem actual_ncMinus_eig(t:ℝ):ncHt t (ncMinusProject t)=C (ncLambdaM t:ℂ)*ncMinusProject t:=ncProject_eigen t _ _ (by rw [add_comm];exact ncLambda_sum t) (ncLambda_charP t)
lemma nc_project_fraction(k x lam mu:ℝ)(h:lam≠mu):(k-mu*x)/(lam-mu)+(k-lam*x)/(mu-lam)=x:=by field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr h.symm];ring
theorem actual_ncProject_sum(t:ℝ):ncPlusProject t+ncMinusProject t=ncLongProject:=by
 have h: ncLambdaP t≠ncLambdaM t:=ne_of_gt (ncLambda_gap t)
 have A:=nc_project_fraction (ncKV1 t) ncX0 (ncLambdaP t) (ncLambdaM t) h
 have B:=nc_project_fraction (ncKV2 t) ncY0 (ncLambdaP t) (ncLambdaM t) h
 unfold ncPlusProject ncMinusProject ncProjectAt ncLongProject
 rw [ncLongState_add]
 congr 1
 · have E:=congrArg Complex.ofReal A;simpa [ncX0] using E
 · have E:=congrArg Complex.ofReal B;simpa [ncY0] using E
lemma ncLongState_gauss(a b:ℂ)(u v:Fin 3):totalGauss u v (ncLongState a b)=0:=by
 rw [ncLongState,totalGauss_sub,totalGauss_product,totalGauss_product,totalGauss_C,totalGauss_C,ncLongU_gauss,ncLongR_gauss];ring
lemma ncHt_hermitian(t:ℝ)(F G:Poly 2 3)(hF:∀u v,totalGauss u v F=0)(hG:∀u v,totalGauss u v G=0):Gaussian.inner (ncHt t F) G=Gaussian.inner F (ncHt t G):=by
 unfold ncHt
 rw [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_const_mul_actual_left,inner_const_mul_actual_right,actual_ncD2_hermitian,actual_ncD4_hermitian _ _ hF hG];simp
lemma ncPlus_gauss(t:ℝ)(u v:Fin 3):totalGauss u v (ncPlusProject t)=0:=ncLongState_gauss _ _ u v
lemma ncMinus_gauss(t:ℝ)(u v:Fin 3):totalGauss u v (ncMinusProject t)=0:=ncLongState_gauss _ _ u v
theorem actual_ncProject_orth(t:ℝ):Gaussian.inner (ncPlusProject t) (ncMinusProject t)=0:=by
 have H:=ncHt_hermitian t (ncPlusProject t) (ncMinusProject t) (ncPlus_gauss t) (ncMinus_gauss t)
 rw [actual_ncPlus_eig,actual_ncMinus_eig,inner_const_mul_actual_left,inner_const_mul_actual_right] at H
 simp only [Complex.conj_ofReal] at H
 have E:((ncLambdaP t:ℂ)-(ncLambdaM t:ℂ))*Gaussian.inner (ncPlusProject t) (ncMinusProject t)=0:=by linear_combination H
 exact (mul_eq_zero.mp E).resolve_left (by apply sub_ne_zero.mpr;exact_mod_cast (ne_of_gt (ncLambda_gap t)))
lemma ncLongState_protected_orth(a b:ℂ):Gaussian.inner (ncLongState a b) ncProtectedProject=0:=by rw [ncLongState,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,inner_const_mul_actual_left,inner_const_mul_actual_left,ncProtected_U_orth,ncProtected_R_orth,mul_zero,mul_zero,sub_self]
#print axioms actual_ncPlus_eig
#print axioms actual_ncMinus_eig
#print axioms actual_ncProject_sum
#print axioms actual_ncProject_orth
end AdS5CFT4.Protected.TwoLoopBPS
